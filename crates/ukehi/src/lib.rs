//! Ukehi: proof obligations from Makoto Core and their encoding in the logic
//! (`kotowari/04-verification.md`, appendix `kotowari/A1-logic-encoding.md`).
//!
//! Ukehi is in the trusted computing base: it turns a Core program into the **complete,
//! ordered list of proof obligations**, each with one canonical goal, and into the exact
//! Lean text of the trusted definitions (`MakotoPkg/Defs.lean`) and goals
//! (`MakotoPkg/Goals.lean`). It never runs Lean; elaboration and replay belong to Saniwa.
//!
//! ```text
//! enumerate(&Program) -> Obligations            ch. 04 §1–§2: ids, classes, goals, ledger
//! enumerate_with(&Program, Rules) -> Obligations [0.2] rules version 2 adds ch. 04 §9
//! emit(&Program, &Obligations) -> LeanBundle    A1: Defs/Goals text, name map, digests
//! ```
//!
//! - Goals are terms of a small logic AST ([`term`]) built with scoped binder identities;
//!   printed names are assigned per declaration (A1 §2), so substitution never captures.
//! - For `makoto-linear/5`, [`closed_test_sites`] selects the assertions whose
//!   [`closed_test_statement`] binds both the Core program and the modular goal.
//! - [`proofs`] parses and writes `proofs/<module>/<item>.proof` (appendix A2 §7).
//! - [`report`] renders `explain`, the AI-protocol request (ch. 04 §8) and the provisional
//!   `makoto.proof_report.v0` (ch. 07 §4.1).
//!
//! Diagnostic codes are listed in [`names`].

mod closed_test;
mod contract_cases;
pub mod compat;
mod contracts;
mod countdown;
mod datatype;
mod defs;
mod ground;
mod footprint;
pub use footprint::{element_range, FoldFootprint, ReadFootprint};
pub mod emit;
mod enumerate;
mod equations;
mod unfold;
pub mod model;
pub mod names;
pub mod proofs;
mod profile;
mod render;
pub mod report;
mod scope;
mod sum;
mod symex;
pub mod term;

pub use closed_test::{closed_test_digest, closed_test_sites, closed_test_statement, CLOSED_TEST_RULE_VERSION};
pub use countdown::Countdowns;
pub use datatype::Datatypes;
pub use emit::{
    base_digest, definitions_digest, emit, emit_with_jobs, emit_with_prelude, goal_digest, goal_digest_with, prelude_digest,
    prelude_digest_of, support_digest, GoalName, LeanBundle, NameMap, LEAN_OPTIONS, PRELUDE_LEAN, RULE_VERSION, RULE_VERSION_2,
};
pub use enumerate::{enumerate, enumerate_with};
pub use unfold::DefinitionBodies;
pub use sum::GuardedSums;
pub use model::{Class, Family, Goal, GoalBinder, Hyp, ItemKind, LedgerEntry, LedgerKind, Obligation, Obligations, Rules};
pub use proofs::{
    default_script, normalize_script, parse_id, parse_proof_file, rewrite_digest, script_digest, wrapper,
    write_proof_file, ProofEntry, ProofFile, ProofStore, ScriptState,
};
pub use report::{ai_request, explain, proof_report, OpenReason, Verdict};
