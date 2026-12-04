use sha2::{Digest, Sha256};
use std::path::Path;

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
