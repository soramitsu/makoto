//! Exercise the binary Norito example with the normal package manifest and the built CLI.

mod common;

use common::{kamotsu, repo};

#[test]
fn norito_package_roundtrips_and_rejects_malformed_inputs() {
    let package = repo().join("examples/norito");
    let sample = kamotsu(&package, &["run"]);
    assert_eq!(sample.code, 0, "{}", sample.summary());
    assert_eq!(sample.stdout, b"Decoded 10 UTF-8 bytes from a 51-byte Norito frame.\n");

    let suite = kamotsu(&package, &["test"]);
    assert_eq!(suite.code, 0, "{}", suite.summary());
    for name in ["frame::rejects_malformed_frames", "payload::prefix_canonicality", "collections::map_entry_boundaries"] {
        assert!(
            suite.messages.iter().any(|m| m["kind"] == "test" && m["name"] == name && m["passed"] == true),
            "missing passing test {name}"
        );
    }
}
