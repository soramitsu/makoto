//! Generated names (appendix A1 §2) and Ukehi's diagnostic codes.
//!
//! # Diagnostic codes
//!
//! | Code | Meaning |
//! | --- | --- |
//! | `U0001` | a source identifier (module, item, type, field, variant, local or binder name) is outside `[A-Za-z_][A-Za-z0-9_]*` and cannot be embedded in a generated name |
//! | `U0002` | Core that this rule version cannot encode: an inconsistency the Core validator should have rejected (internal error) |
//! | `U0003` | two obligations received the same identity (internal error) |
//! | `U0004` | the generated definitions have no dependency-ready order (a cycle the validator should have rejected) |
//! | `U0005` | a generated term could not be printed (an unbound variable; internal error) |
//! | `U0006` | an external host operation has no compiler proof rule |
//! | `U0007` | [0.2, rules version 2] an intrinsic record without an `Intrinsic`-origin contract (ch. 04 §9.12 rule 1); names the record and its first caller |
//! | `U0008` | [0.2, rules version 2] a host intrinsic contract outside the shapes H1–H6 of ch. 04 §9.12, found when `std::intrinsics` is loaded |
//! | `U0101` | proof script file: a line beginning with `-- @goal` is not a well-formed header |
//! | `U0102` | proof script file: text other than blank and `--` comment lines before the first header |
//! | `U0103` | proof script files: two entries for one obligation id |
//! | `U0104` | proof script file: an entry whose obligation id is not in the regenerated goal list (orphan) |
//! | `U0105` | proof script file: an entry for an obligation of another item than the file is named for |
//! | `U0106` | proof script file: the path is not `proofs/<module>/<item>.proof` |
//!
//! Proof-script entries whose recorded digest differs from the regenerated one are *stale*;
//! that is a status, not an error (appendix A2 §7).

use makoto_base::{Diagnostic, Span};
use makoto_core::LocalOrigin;

pub const U_IDENT: &str = "U0001";
pub const U_SHAPE: &str = "U0002";
pub const U_DUP_ID: &str = "U0003";
pub const U_DEFS_ORDER: &str = "U0004";
pub const U_PRINT: &str = "U0005";
pub const U_CHECKED_ONLY: &str = "U0006";
/// [0.2] Rules version 2: an intrinsic record (`Heap`, `Sync` or `Host`) carries no
/// `Intrinsic`-origin clause set. Replaces, under rules version 2, the whole-program
/// `U0006`; a program under rules version 1 (manifest `0.1.0`) keeps `U0006` unchanged.
pub const U_NO_CONTRACT: &str = "U0007";
/// [0.2] Rules version 2: the clauses of a host record fall outside H1–H6 (a `requires`, a
/// second result-range clause, a window clause of another shape, `written(out)` outside the
/// eight crypto records, …; ch. 04 §9.12, fixture S2-31).
pub const U_HOST_CONTRACT_SHAPE: &str = "U0008";
pub const U_PROOF_HEADER: &str = "U0101";
pub const U_PROOF_PREAMBLE: &str = "U0102";
pub const U_PROOF_DUPLICATE: &str = "U0103";
pub const U_PROOF_ORPHAN: &str = "U0104";
pub const U_PROOF_WRONG_ITEM: &str = "U0105";
pub const U_PROOF_PATH: &str = "U0106";

pub(crate) type R<T> = Result<T, Diagnostic>;

/// An internal-consistency failure: validated Core never produces one.
pub(crate) fn shape(span: Span, msg: impl Into<String>) -> Diagnostic {
    Diagnostic::error(U_SHAPE, span, format!("Ukehi cannot encode this Core: {}", msg.into()))
        .with_note("this is an internal error: the Core validator should have rejected it")
}

/// Whether `s` is in the source identifier alphabet `[A-Za-z_][A-Za-z0-9_]*`.
pub fn is_ident(s: &str) -> bool {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) if c.is_ascii_alphabetic() || c == '_' => {}
        _ => return false,
    }
    cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Re-validate an identifier before it is embedded in a generated name (A1 §2).
pub(crate) fn ident<'a>(s: &'a str, what: &str, span: Span) -> R<&'a str> {
    if is_ident(s) {
        Ok(s)
    } else {
        Err(Diagnostic::error(
            U_IDENT,
            span,
            format!("{what} `{}` cannot be embedded in a generated name", s.escape_debug()),
        )
        .with_note("generated names admit only identifiers matching [A-Za-z_][A-Za-z0-9_]*"))
    }
}

/// [0.2] Whether `s` is a canonical synthetic item name of ch. 03 §6.1 (`makoto_core::names`):
/// identifier characters and the punctuation `< > { } ( ) [ ] , ; : #`, with balanced
/// brackets, and spaces only in ` as ` (`<T as m::Tr>::m`). Such a name is the item component
/// of an instance's identities (ch. 04 §9.13). The identity `item#s<site>.<class>.<n>` stays
/// parseable: the name has no `.`, and nothing after the identity's last `#` comes from it.
pub(crate) fn is_canonical_item(s: &str) -> bool {
    if s.is_empty() || s.replace(" as ", "").contains(' ') || s.starts_with(' ') || s.ends_with(' ') {
        return false;
    }
    let mut open = Vec::new();
    for c in s.chars() {
        match c {
            '<' | '{' | '(' | '[' => open.push(c),
            '>' | '}' | ')' | ']' => {
                let want = match c {
                    '>' => '<',
                    '}' => '{',
                    ')' => '(',
                    _ => '[',
                };
                if open.pop() != Some(want) {
                    return false;
                }
            }
            c if c.is_ascii_alphanumeric() || matches!(c, '_' | ',' | ';' | ':' | '#' | ' ') => {}
            _ => return false,
        }
    }
    open.is_empty()
}

/// [0.2] Whether `s` is the name of a dispatch function, `{fn#d}::call` with `d` sixteen
/// lower-case hex digits (`makoto_core::names::fn_type_call_name`, ch. 03 §6.1).
pub(crate) fn is_dispatch_name(s: &str) -> bool {
    s.strip_prefix("{fn#")
        .and_then(|r| r.strip_suffix("}::call"))
        .is_some_and(|d| d.len() == 16 && d.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)))
}

/// The spelling of version `k` of a local (A1 §2): `x<k>_<name>`, `x<k>s<d>_<name>`,
/// `t<n>_<k>`.
pub(crate) fn version(origin: &LocalOrigin, k: u32, span: Span) -> R<String> {
    Ok(match origin {
        LocalOrigin::Source { name, shadow: 0 } => format!("x{k}_{}", ident(name, "local", span)?),
        LocalOrigin::Source { name, shadow } => format!("x{k}s{shadow}_{}", ident(name, "local", span)?),
        LocalOrigin::Temp(n) => format!("t{n}_{k}"),
    })
}

/// The spelling of a bound variable (A1 §2): `b<id>_<name>`.
pub(crate) fn bound(id: u32, name: &str, span: Span) -> R<String> {
    Ok(format!("b{id}_{}", ident(name, "bound variable", span)?))
}

/// A source-level name of a local for descriptions (never part of a generated term).
pub(crate) fn local_source(origin: &LocalOrigin) -> String {
    match origin {
        LocalOrigin::Source { name, shadow: 0 } => name.clone(),
        LocalOrigin::Source { name, shadow } => format!("{name} (shadow {shadow})"),
        LocalOrigin::Temp(n) => format!("temporary {n}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alphabet() {
        assert!(is_ident("a"));
        assert!(is_ident("_x9"));
        assert!(is_ident("Hello_World"));
        assert!(!is_ident(""));
        assert!(!is_ident("9a"));
        assert!(!is_ident("a-b"));
        assert!(!is_ident("a b"));
        assert!(!is_ident("é"));
        assert!(!is_ident("@example1"));
        assert!(!is_ident("a.b"));
    }

    #[test]
    fn versions_are_injective() {
        let s = |n: &str, d: u32| LocalOrigin::Source { name: n.into(), shadow: d };
        let v = |o: &LocalOrigin, k| version(o, k, Span::DUMMY).unwrap();
        assert_eq!(v(&s("a", 0), 0), "x0_a");
        assert_eq!(v(&s("a", 2), 13), "x13s2_a");
        assert_eq!(v(&LocalOrigin::Temp(3), 1), "t3_1");
        // `s` before the underscore distinguishes shadows from names starting with `s`.
        assert_ne!(v(&s("s1_a", 0), 1), v(&s("a", 1), 1));
        assert_eq!(v(&s("s1_a", 0), 1), "x1_s1_a");
        assert_eq!(v(&s("a", 1), 1), "x1s1_a");
        assert!(version(&s("a-b", 0), 0, Span::DUMMY).is_err());
        assert_eq!(bound(4, "i", Span::DUMMY).unwrap(), "b4_i");
    }
}
