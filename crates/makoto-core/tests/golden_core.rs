//! Fixture S2-22 as a unit test over stored Core (`kotowari/03-core.md` §6.1, canonical-form
//! rule): the canonical Core of the seven acceptance packages and `libraries/norito`, as
//! printed by the 0.1 toolchain, decodes into this crate's data model and re-encodes to the
//! same bytes and the same Core digest.
//!
//! `golden/<package>.core.json` is the output of `makotoc emit-core` of the 0.1 baseline
//! toolchain (master `69633f3`) for `examples/<package>`. The file for `norito` is the output
//! of the 0.1 `makotoc` of commit `90a2dd10` for the sources that
//! `python3 libraries/checkout.py --export-release norito NEW_DIRECTORY` writes. Its patch adds
//! the `sha2::compress` examples that `check` requires. `golden/digests.txt` holds the Core
//! digests that the same runs reported. The front-end side of the fixture (the 0.2 front end lowers the same sources to
//! the same bytes) is `crates/kamotsu/tests/core_golden.rs`.

use makoto_base::{digest, DigestKind};
use makoto_core::Program;
use std::path::PathBuf;

fn golden_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/golden")
}

/// `(package, digest)` pairs of `golden/digests.txt`.
fn digests() -> Vec<(String, String)> {
    let text = std::fs::read_to_string(golden_dir().join("digests.txt")).unwrap();
    text.lines()
        .map(|l| {
            let (name, d) = l.split_once(' ').unwrap();
            (name.to_owned(), d.to_owned())
        })
        .collect()
}

#[test]
fn golden_core_reencodes_byte_identically_with_its_digest() {
    let all = digests();
    let names: Vec<&str> = all.iter().map(|(n, _)| n.as_str()).collect();
    assert_eq!(names, ["codec", "divrem", "fill", "ledger", "mask", "norito", "search", "transfer"]);
    for (name, want) in &all {
        let bytes = std::fs::read(golden_dir().join(format!("{name}.core.json"))).unwrap();
        let text = std::str::from_utf8(&bytes).unwrap();
        let canonical = text.strip_suffix('\n').expect("emit-core ends its output with a newline");
        // The stored digest is the digest of the stored bytes (independent of the data model).
        assert_eq!(&format!("sha256:{}", digest(DigestKind::Core, canonical.as_bytes()).to_hex()), want, "{name}");
        let program: Program = serde_json::from_str(canonical).unwrap_or_else(|e| panic!("{name}: {e}"));
        let again = program.to_canonical_json().unwrap();
        assert!(again == canonical, "{name}: canonical Core changed under the extended data model");
        assert_eq!(&format!("sha256:{}", program.digest().unwrap().to_hex()), want, "{name}");
    }
}
