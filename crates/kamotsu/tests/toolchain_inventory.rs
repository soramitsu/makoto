use sha2::{Digest, Sha256};
use std::path::Path;

#[test]
fn build_identity_binds_the_embedded_standard_library_and_contracts() {
    let sources: &[(&str, &[u8])] = include!(concat!(env!("OUT_DIR"), "/std_files.rs"));
    let inventory: Vec<(String, String)> =
        serde_json::from_str(include_str!(concat!(env!("OUT_DIR"), "/toolchain_sources.json"))).unwrap();
    let standard: Vec<_> = inventory.into_iter().filter(|(name, _)| name.starts_with("std/")).collect();
    let expected: Vec<_> = sources
        .iter()
        .map(|(name, bytes)| (format!("std/{name}"), format!("{:x}", Sha256::digest(bytes))))
        .collect();
    assert_eq!(standard, expected);
    let (_, contracts) = sources.iter().find(|(name, _)| *name == "intrinsics.spec.mkt").unwrap();
    assert_eq!(*contracts, makoto_front::INTRINSIC_CONTRACTS);
}

#[test]
fn build_identity_binds_exact_formal_toolchain_inputs() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let inventory = include_str!(concat!(env!("OUT_DIR"), "/toolchain_sources.json"));
    let records: Vec<(String, String)> = serde_json::from_str(inventory).unwrap();
    for path in [
        "formal/lean/lean-toolchain.sha256",
        "formal/lean/lake-manifest.json",
        "formal/saniwa/lake-manifest.json",
    ] {
        let bytes = std::fs::read(root.join(path)).unwrap();
        let expected = format!("{:x}", Sha256::digest(bytes));
        let (_, recorded) = records
            .iter()
            .find(|(file, _)| file == path)
            .unwrap_or_else(|| panic!("missing toolchain input {path}"));
        assert_eq!(recorded, &expected, "toolchain input {path}");
    }
}
