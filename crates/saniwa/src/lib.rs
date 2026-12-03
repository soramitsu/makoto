//! Saniwa's trusted boundary. The caller supplies Ukehi's regenerated modules and ordered
//! identities. The producer only returns evidence. Only `check` can return an accepted proof.
mod base;
pub mod bundle;
mod driver;
pub mod evidence;
mod process;
pub mod scripts;
mod toolchain;

pub use base::{Base, GeneratedGoals};
pub use driver::{check, check_bytes, check_many, produce, produce_many, ProduceError, Produced, Verdict, BATCH_SIZE};
pub use evidence::Evidence;
pub use toolchain::Toolchain;

use makoto_base::{Diagnostic, Diagnostics, Span};

// W0001: the pinned toolchain is absent. W0002: toolchain provisioning failed (Lean's
// messages, bounded, as notes). W0003: invalid generated base, diagnostic from generation
// (the frontend's messages, bounded, as notes, in terms of generated names), or artifact
// integrity failure.
// W0004: unknown verifier-selected obligation. W0005: producer sandbox unavailable.
// W0006: producer diagnostics, unfinished goals, unsupported export or a deterministic
// resource bound of the producer.
// W0007: replay rejected the proof. W0008: replay could not finish on this host.
// W0009: invalid invocation or filesystem operation. W0010: invalid proof-script file.
// W0011: installed or compiled toolchain artifacts failed their approval checks.
// W0012: the host watchdog stopped a producer process (inconclusive; never a failed proof).
fn error(code: &str, message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(code, Span::DUMMY, message)
}

fn diagnostics(d: Diagnostic) -> Diagnostics {
    let mut errors = Diagnostics::new();
    errors.push(d);
    errors
}

/// Read one regular evidence file with the A2 byte ceiling applied before allocation.
pub fn evidence_bytes(path: &std::path::Path) -> Result<Vec<u8>, Diagnostic> {
    process::read_regular(path, evidence::MAX_EVIDENCE_BYTES)
}
