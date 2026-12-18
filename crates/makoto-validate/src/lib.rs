//! Well-formedness validator, human-readable printer, builder API and shared sample programs
//! for Makoto Core (`kotowari/03-core.md`).
//!
//! - [`validate`] / [`validate_partial`]: the well-formedness rules of ch. 03 §3 (codes
//!   `E0900`–`E0918`, documented in [`validate`](mod@validate)). A failure is an internal
//!   compiler error.
//! - [`pretty`](fn@pretty): a stable, human-readable rendering of a whole program.
//! - [`build`]: construct Core by hand (tests and fixtures).
//! - [`samples`]: hand-built Core programs shared by the interpreter, Ukehi and the back end.

pub mod build;
pub mod dependencies;
pub mod predicate_cycles;
pub mod pretty;
pub mod samples;
pub mod validate;

pub use pretty::pretty;
pub use validate::{validate, validate_02, validate_partial};
