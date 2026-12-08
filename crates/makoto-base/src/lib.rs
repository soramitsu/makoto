//! Shared foundations of the Makoto toolchain: source positions, diagnostics, Makoto canonical
//! JSON and domain-separated digests.
//!
//! Everything here is in the trusted computing base (`kotowari/00-charter.md` §4) and is kept
//! deliberately small.

pub mod canon;
pub mod diag;
pub mod digest;
pub mod span;

pub use canon::{from_canonical, to_canonical, CanonError};
pub use diag::{Diagnostic, Diagnostics, Severity};
pub use digest::{digest, Digest, DigestKind};
pub use span::{FileId, LineCol, SourceFile, SourceMap, Span};

#[cfg(windows)]
pub mod windows_fs;
