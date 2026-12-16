//! Makoto syntax: the lexer, the span-carrying AST, the parser, and Misogi, the canonical
//! formatter (`kotowari/01-language.md` §1–§2, `kotowari/02-specification.md`,
//! `kotowari/05-toolchain.md` §9–§10).
//!
//! Entry points:
//!
//! * [`parse_file`] — one source file of a given [`FileRole`] to an [`ast::File`] and its
//!   diagnostics (stable codes in [`codes`]);
//! * [`format()`] / [`format_file`] — Misogi;
//! * [`decode_source`] — the UTF-8 check that precedes parsing;
//! * [`debug::print_file`] — a deterministic S-expression rendering of a tree;
//! * [`profile`] — the 0.2 refusal messages, and the constructs of a file beyond 0.1.
//!
//! Nothing here depends on the environment, the clock or hash-map order: the same bytes give
//! the same tree, diagnostics and formatted text.

pub mod ast;
pub mod codes;
pub mod debug;
pub mod lexer;
mod misogi;
mod parser;
pub mod profile;

pub use ast::FileRole;
pub use misogi::WIDTH as FORMAT_WIDTH;

use makoto_base::{Diagnostic, Diagnostics, FileId, Span};

/// Parse one source file.
///
/// `role` is the file's role from its name (see [`FileRole::from_path`]); the item
/// restrictions of that role (ch. 02 §10.1) are enforced as diagnostics. Spans in the tree and
/// the diagnostics refer to `file`. Diagnostics are sorted by position, then code. If they
/// contain an error the tree is partial (see [`ast`]) and must not be lowered.
pub fn parse_file(file: FileId, role: FileRole, source: &str) -> (ast::File, Diagnostics) {
    let p = parser::parse(file, Some(role), source);
    (p.file, p.diags)
}

/// Misogi: format a source file in the one canonical style. Equivalent to
/// [`format_file`]`(FileId(0), source)`.
pub fn format(source: &str) -> Result<String, Diagnostics> {
    format_file(FileId(0), source)
}

/// Misogi: format a source file in the one canonical style.
///
/// The result differs from `source` only in whitespace, the placement of comments and
/// trailing commas; formatting it again returns it unchanged. A file with syntax errors is
/// refused with its parse diagnostics (spans refer to `file`). File-role restrictions are not
/// checked: any syntactically valid file can be formatted.
pub fn format_file(file: FileId, source: &str) -> Result<String, Diagnostics> {
    misogi::format_file(file, source)
}

/// Check that a source file is well-formed UTF-8 (ch. 01 §1) and return it as text. The
/// diagnostic ([`codes::INVALID_UTF8`]) points at the first invalid byte.
pub fn decode_source(file: FileId, bytes: &[u8]) -> Result<&str, Diagnostic> {
    std::str::from_utf8(bytes).map_err(|e| {
        let lo = e.valid_up_to();
        let hi = (lo + e.error_len().unwrap_or(1)).min(bytes.len());
        Diagnostic::error(
            codes::INVALID_UTF8,
            Span::new(file, lo as u32, hi as u32),
            "source file is not well-formed UTF-8",
        )
    })
}

#[cfg(test)]
mod source_tests;

#[cfg(test)]
mod diagnostic_tests;
