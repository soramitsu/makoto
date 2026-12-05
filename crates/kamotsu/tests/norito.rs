//! Exercise the binary Norito example in the interpreter component while source proofs are open.

mod common;

use common::repo;

#[test]
fn norito_package_roundtrips_and_rejects_malformed_inputs() {
    let package = kamotsu::load(&repo().join("examples/norito"))
        .unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
    let interp = makoto_interp::Interpreter::new(package.program()).unwrap();
    let mut output = Vec::new();
    let sample = interp.run_entry(&mut output).unwrap();
    assert_eq!(sample.exit_status, Some(0));
    assert!(sample.run.contracts_ok());
    assert_eq!(output, b"Decoded 10 UTF-8 bytes from a 51-byte Norito frame.\n");

    let suite = interp.run_tests(&mut std::io::sink()).unwrap();
    assert!(suite.tests.iter().all(|test| test.passed()), "{suite:?}");
    for name in ["frame::rejects_malformed_frames", "payload::prefix_canonicality", "collections::map_entry_boundaries"] {
        assert!(
            suite.tests.iter().any(|test| test.name.to_string() == name && test.passed()),
            "missing passing test {name}"
        );
    }
}
