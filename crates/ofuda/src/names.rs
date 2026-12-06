//! Syntax of the names this crate handles: identifiers, qualified item names, package paths,
//! source-location text, toolchain tokens and obligation ids.
//!
//! Obligation ids are opaque to this crate except for their syntax and their class
//! (`crates/makoto-core` `Stmt`, `kotowari/04-verification.md` §1):
//!
//! ```text
//! <module>::<item>#s<site>.<class>.<n>     statement-level: site from 0, n from 1
//! <module>::<item>#d.<class>.<n>           declaration-level: n from 1
//! ```
//!
//! `<module>` is an identifier; `<item>` is an identifier or `@example<k>` (`k` from 1), the
//! name of an anonymous example item.

use std::fmt;

/// `[A-Za-z_][A-Za-z0-9_]*`, other than the reserved `_` (`kotowari/01-language.md` §1).
pub fn is_identifier(s: &str) -> bool {
    let b = s.as_bytes();
    match b.first() {
        Some(c) if c.is_ascii_alphabetic() || *c == b'_' => {}
        _ => return false,
    }
    s != "_" && b.iter().all(|c| c.is_ascii_alphanumeric() || *c == b'_')
}

/// `@example<k>` with `k` a decimal numeral from 1, no leading zeros.
pub fn is_example_item(s: &str) -> bool {
    match s.strip_prefix("@example") {
        Some(k) => parse_decimal(k).is_some_and(|k| k >= 1),
        None => false,
    }
}

/// The name of an item: an identifier or an example name.
pub fn is_item_name(s: &str) -> bool {
    is_identifier(s) || is_example_item(s)
}

/// `module::item` with an identifier module and an item name.
pub fn is_qualified_name(s: &str) -> bool {
    match s.split_once("::") {
        Some((m, i)) => is_identifier(m) && is_item_name(i),
        None => false,
    }
}

/// `module::name` with both parts identifiers (a function, never an example).
pub fn is_function_name(s: &str) -> bool {
    match s.split_once("::") {
        Some((m, i)) => is_identifier(m) && is_identifier(i),
        None => false,
    }
}

/// `module::@example<k>`.
pub fn is_example_name(s: &str) -> bool {
    match s.split_once("::") {
        Some((m, i)) => is_identifier(m) && is_example_item(i),
        None => false,
    }
}

/// A package name: an ASCII letter, then ASCII letters, digits, `_` or `-`; at most 64 bytes.
/// It names the artifact file, so nothing else is accepted.
pub fn is_package_name(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty()
        && b.len() <= 64
        && b[0].is_ascii_alphabetic()
        && b.iter().all(|c| c.is_ascii_alphanumeric() || *c == b'_' || *c == b'-')
}

/// A version `MAJOR.MINOR.PATCH`, decimal numerals without leading zeros.
pub fn is_version(s: &str) -> bool {
    version_components(s).is_some()
}

/// Numeric sort key for a Makoto package version.
pub fn version_components(s: &str) -> Option<[u32; 3]> {
    let mut parts = s.split('.');
    let version = [
        parse_decimal(parts.next()?)?,
        parse_decimal(parts.next()?)?,
        parse_decimal(parts.next()?)?,
    ];
    parts.next().is_none().then_some(version)
}

/// A registry dependency requirement with Cargo's semver range syntax, matched
/// against the stable three-component versions supported by package manifests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VersionRange(semver::VersionReq);

impl VersionRange {
    pub fn parse(text: &str) -> Result<Self, String> {
        semver::VersionReq::parse(text).map(Self).map_err(|e| e.to_string())
    }

    pub fn matches(&self, version: &str) -> bool {
        version_components(version).is_some_and(|[major, minor, patch]| {
            self.0.matches(&semver::Version::new(major.into(), minor.into(), patch.into()))
        })
    }

    /// The floor of the range: its inclusive declared stable endpoint, the release
    /// `kamotsu test --bounds` forces (`kotowari/05-toolchain.md` §2.4).
    ///
    /// Each comparator written with `^` (also the bare default), `~`, `=`, `>=` or a numeric
    /// prefix and a wildcard contributes its numeric endpoint, omitted components filled
    /// with zero, so `1`, `^0.2`, `~1.4`, `=2.3` and `1.2.*` contribute `1.0.0`, `0.2.0`,
    /// `1.4.0`, `2.3.0` and `1.2.0`. A strict `>`, an upper bound, a prerelease endpoint
    /// and `*` contribute nothing. The floor is the greatest contribution, provided it is a
    /// Makoto version (`u32` components) that the entire range admits; otherwise there is
    /// none. No successor is ever invented and no index is consulted.
    pub fn floor(&self) -> Option<String> {
        use semver::Op;
        let endpoint = self
            .0
            .comparators
            .iter()
            .filter(|c| {
                c.pre.is_empty()
                    && matches!(c.op, Op::Caret | Op::Tilde | Op::Exact | Op::GreaterEq | Op::Wildcard)
            })
            .map(|c| [c.major, c.minor.unwrap_or(0), c.patch.unwrap_or(0)])
            .max()?;
        let [major, minor, patch] = endpoint;
        let floor = format!("{major}.{minor}.{patch}");
        // `matches` refuses a component beyond `u32`, so this also checks that it fits.
        self.matches(&floor).then_some(floor)
    }
}

/// A toolchain identity token: non-empty ASCII letters, digits and `. _ / + -`, at most 128
/// bytes (kernel names and versions, portfolio and profile ids, recipe ids, targets).
pub fn is_token(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 128
        && s.bytes().all(|c| c.is_ascii_alphanumeric() || matches!(c, b'.' | b'_' | b'/' | b'+' | b'-'))
}

/// A single line of free text: non-empty, no control characters, no leading or trailing
/// space (tool versions such as `Apple clang 21.0.0`).
pub fn is_line_text(s: &str) -> bool {
    !s.is_empty() && !s.starts_with(' ') && !s.ends_with(' ') && !s.chars().any(char::is_control)
}

/// A name without whitespace or control characters (ledger entry ids, axiom names, reviewer
/// keys).
pub fn is_opaque_name(s: &str) -> bool {
    !s.is_empty() && !s.chars().any(|c| c.is_whitespace() || c.is_control())
}

/// Check a normalized package-relative path: `/`-separated, non-empty components, none of
/// them `.` or `..`, not absolute, no backslash, colon, NUL or other control character.
/// Such a path cannot escape the package and has exactly one spelling.
pub fn check_package_path(path: &str) -> Result<(), String> {
    if path.is_empty() {
        return Err("empty path".into());
    }
    if path.starts_with('/') {
        return Err(format!("`{path}` is absolute"));
    }
    if let Some(c) = path.chars().find(|c| c.is_control() || matches!(c, '\\' | ':')) {
        return Err(format!("`{}` contains the character {c:?}", path.escape_debug()));
    }
    for comp in path.split('/') {
        match comp {
            "" => return Err(format!("`{path}` has an empty component")),
            "." | ".." => return Err(format!("`{path}` has a `{comp}` component")),
            _ => {}
        }
    }
    Ok(())
}

/// A source location as written in an Ofuda: `path:line:col`, a package path and one-based
/// decimal line and column (`kotowari/05-toolchain.md` §10).
pub fn is_location(s: &str) -> bool {
    let mut it = s.rsplitn(3, ':');
    let (Some(col), Some(line), Some(path)) = (it.next(), it.next(), it.next()) else {
        return false;
    };
    check_package_path(path).is_ok()
        && parse_decimal(line).is_some_and(|n| n >= 1)
        && parse_decimal(col).is_some_and(|n| n >= 1)
}

/// A decimal numeral without sign or leading zeros (`0` itself allowed) that fits in `u32`.
pub fn parse_decimal(s: &str) -> Option<u32> {
    if s.is_empty() || !s.bytes().all(|c| c.is_ascii_digit()) || (s.len() > 1 && s.starts_with('0')) {
        return None;
    }
    s.parse().ok()
}

/// A family of obligation classes (`kotowari/04-verification.md` §1.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Family {
    MemorySafety,
    ArithmeticSafety,
    FunctionalCorrectness,
    Termination,
    SpecWellformedness,
    SpecificationEvidence,
}

impl Family {
    pub const ALL: [Family; 6] = [
        Family::MemorySafety,
        Family::ArithmeticSafety,
        Family::FunctionalCorrectness,
        Family::Termination,
        Family::SpecWellformedness,
        Family::SpecificationEvidence,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            Family::MemorySafety => "memory_safety",
            Family::ArithmeticSafety => "arithmetic_safety",
            Family::FunctionalCorrectness => "functional_correctness",
            Family::Termination => "termination",
            Family::SpecWellformedness => "spec_wellformedness",
            Family::SpecificationEvidence => "specification_evidence",
        }
    }
}

impl fmt::Display for Family {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// An obligation class (`kotowari/04-verification.md` §1.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ObligationClass {
    Bounds,
    Overflow,
    DivZero,
    Shift,
    Unreachable,
    Precondition,
    Postcondition,
    InvariantEntry,
    InvariantPreserved,
    Refinement,
    Assert,
    Lemma,
    Termination,
    SpecWf,
    Example,
}

impl ObligationClass {
    pub const ALL: [ObligationClass; 15] = [
        ObligationClass::Bounds,
        ObligationClass::Overflow,
        ObligationClass::DivZero,
        ObligationClass::Shift,
        ObligationClass::Unreachable,
        ObligationClass::Precondition,
        ObligationClass::Postcondition,
        ObligationClass::InvariantEntry,
        ObligationClass::InvariantPreserved,
        ObligationClass::Refinement,
        ObligationClass::Assert,
        ObligationClass::Lemma,
        ObligationClass::Termination,
        ObligationClass::SpecWf,
        ObligationClass::Example,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            ObligationClass::Bounds => "bounds",
            ObligationClass::Overflow => "overflow",
            ObligationClass::DivZero => "div_zero",
            ObligationClass::Shift => "shift",
            ObligationClass::Unreachable => "unreachable",
            ObligationClass::Precondition => "precondition",
            ObligationClass::Postcondition => "postcondition",
            ObligationClass::InvariantEntry => "invariant_entry",
            ObligationClass::InvariantPreserved => "invariant_preserved",
            ObligationClass::Refinement => "refinement",
            ObligationClass::Assert => "assert",
            ObligationClass::Lemma => "lemma",
            ObligationClass::Termination => "termination",
            ObligationClass::SpecWf => "spec_wf",
            ObligationClass::Example => "example",
        }
    }

    pub fn parse(s: &str) -> Option<ObligationClass> {
        ObligationClass::ALL.into_iter().find(|c| c.as_str() == s)
    }

    /// The family the class belongs to (ch. 04 §1.1).
    pub fn family(self) -> Family {
        use ObligationClass::*;
        match self {
            Bounds => Family::MemorySafety,
            Overflow | DivZero | Shift => Family::ArithmeticSafety,
            Unreachable | Precondition | Postcondition | InvariantEntry | InvariantPreserved
            | Refinement | Assert | Lemma => Family::FunctionalCorrectness,
            Termination => Family::Termination,
            SpecWf => Family::SpecWellformedness,
            Example => Family::SpecificationEvidence,
        }
    }
}

impl fmt::Display for ObligationClass {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A syntactically valid obligation id. Constructed only by [`ObligationId::parse`].
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ObligationId {
    text: String,
    class: ObligationClass,
    /// Byte length of `module::item`.
    item_len: usize,
}

impl ObligationId {
    /// Parse and validate an id of either form. The error explains what is wrong.
    pub fn parse(s: &str) -> Result<ObligationId, String> {
        let bad = |why: &str| Err(format!("`{}` is not an obligation id: {why}", s.escape_debug()));
        let Some((item_path, rest)) = s.split_once('#') else {
            return bad("no `#`");
        };
        if !is_qualified_name(item_path) {
            return bad("expected `<module>::<item>` before `#`");
        }
        let parts: Vec<&str> = rest.split('.').collect();
        if parts.len() != 3 {
            return bad("expected `s<site>.<class>.<n>` or `d.<class>.<n>` after `#`");
        }
        match parts[0] {
            "d" => {}
            p => match p.strip_prefix('s') {
                Some(site) if parse_decimal(site).is_some() => {}
                _ => return bad("the site must be `s` followed by a decimal numeral, or `d`"),
            },
        }
        let Some(class) = ObligationClass::parse(parts[1]) else {
            return bad("unknown obligation class");
        };
        if parse_decimal(parts[2]).is_none_or(|n| n < 1) {
            return bad("the ordinal must be a decimal numeral from 1");
        }
        Ok(ObligationId { text: s.to_string(), class, item_len: item_path.len() })
    }

    pub fn as_str(&self) -> &str {
        &self.text
    }

    /// The class component.
    pub fn class(&self) -> ObligationClass {
        self.class
    }

    /// The `module::item` component.
    pub fn item(&self) -> &str {
        &self.text[..self.item_len]
    }
}

impl fmt::Display for ObligationId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

impl fmt::Debug for ObligationId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ObligationId({})", self.text)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identifiers() {
        for ok in ["a", "_a", "main", "A_1", "x9"] {
            assert!(is_identifier(ok), "{ok}");
        }
        for bad in ["", "_", "1a", "a-b", "a.b", "é", "a b", "..", "../x"] {
            assert!(!is_identifier(bad), "{bad}");
        }
        assert!(is_example_item("@example1") && is_example_item("@example12"));
        for bad in ["@example0", "@example01", "@example", "example1x", "@exampleX"] {
            assert!(!is_example_item(bad), "{bad}");
        }
        assert!(is_qualified_name("ledger::@example3"));
        assert!(is_function_name("ledger::transfer") && !is_function_name("ledger::@example3"));
        assert!(is_example_name("ledger::@example3") && !is_example_name("ledger::transfer"));
        assert!(!is_qualified_name("a::b::c") && !is_qualified_name("ab"));
    }

    #[test]
    fn versions_names_tokens() {
        assert!(is_version("0.1.0") && is_version("10.20.30"));
        for bad in ["0.1", "01.0.0", "0.1.0-dev", "0.1.0.0", "a.b.c", ""] {
            assert!(!is_version(bad), "{bad}");
        }
        assert!(is_package_name("ledger") && is_package_name("my-pkg_2"));
        for bad in ["", "1x", "-x", "a/b", "a.b", "é"] {
            assert!(!is_package_name(bad), "{bad}");
        }
        assert!(is_token("ukehi_auto/1") && is_token("arm64-apple-macos") && !is_token("a b"));
        assert!(is_line_text("Apple clang 21.0.0") && !is_line_text(" x") && !is_line_text("a\nb"));
    }

    #[test]
    fn ranges_compare_numeric_stable_package_versions() {
        for (requirement, accepted, refused) in [
            ("^0.2", "0.2.15", "0.3.0"),
            ("1.2.3", "1.10.0", "2.0.0"),
            ("~1.10.2", "1.10.11", "1.11.0"),
            (">=1.2, <1.11", "1.10.0", "1.11.0"),
            ("=2.0.1", "2.0.1", "2.0.2"),
            ("1.*", "1.1.0", "2.0.0"),
            ("*", "4294967295.0.0", "4294967296.0.0"),
            ("*", "0.0.0", "1.0.0-alpha"),
        ] {
            let range = VersionRange::parse(requirement).unwrap();
            assert!(range.matches(accepted), "{accepted} should match {requirement}");
            assert!(!range.matches(refused), "{refused} should fail {requirement}");
        }
        assert!(version_components("1.10.0") > version_components("1.9.100"));
        assert!(version_components("1.02.0").is_none());
        assert!(VersionRange::parse(">=1.0,,<2.0").is_err());
    }

    /// Every row of the floor table (`kotowari/05-toolchain.md` §2.4).
    #[test]
    fn range_floors_are_inclusive_declared_endpoints() {
        for (requirement, floor) in [
            // Bare and explicit caret, tilde, exact, greater-or-equal, numeric wildcards.
            ("1", Some("1.0.0")),
            ("1.2", Some("1.2.0")),
            ("1.2.3", Some("1.2.3")),
            ("^0.2", Some("0.2.0")),
            ("^0", Some("0.0.0")),
            ("^0.0.3", Some("0.0.3")),
            ("^1.2.3", Some("1.2.3")),
            ("~1.4", Some("1.4.0")),
            ("~1", Some("1.0.0")),
            ("~1.4.7", Some("1.4.7")),
            ("=2.3", Some("2.3.0")),
            ("=2", Some("2.0.0")),
            ("=2.3.4", Some("2.3.4")),
            (">=1.1", Some("1.1.0")),
            (">=1", Some("1.0.0")),
            (">=1.*", Some("1.0.0")),
            ("1.2.*", Some("1.2.0")),
            ("1.*", Some("1.0.0")),
            ("1.x", Some("1.0.0")),
            ("1.*.*", Some("1.0.0")),
            (">=4294967295.0.0", Some("4294967295.0.0")),
            // No inclusive Makoto release: the wildcard, upper bounds, strict lower bounds,
            // prerelease endpoints, and endpoints beyond the Makoto version space.
            ("*", None),
            ("<2", None),
            ("<=1.5", None),
            (">1.0", None),
            (">1.0.0", None),
            (">=1.0.0-alpha", None),
            ("^1.2.3-rc.1", None),
            ("=1.0.0-beta", None),
            ("~1.4.0-pre", None),
            ("4294967296.0.0", None),
            ("=1.4294967296", None),
            // Comma conjunctions: the greatest contribution, if the whole range admits it.
            (">=1.2, <1.11", Some("1.2.0")),
            (">=1.2, >=1.5", Some("1.5.0")),
            ("^1.2, >=1.4, <2", Some("1.4.0")),
            ("<2, ~1.4", Some("1.4.0")),
            ("=1.2.3, ^1.0", Some("1.2.3")),
            (">1.0.0, >=1.0.1", Some("1.0.1")),
            (">1.0, >=1.0.1", None),
            (">=1.0.0-alpha, >=1.0.0", Some("1.0.0")),
            ("^1.2, >1.5", None),
            (">=1.2, <1.2", None),
            ("~1.4, =1.3", None),
            (">=2, <1", None),
            (">=1.0.0-alpha, <2", None),
            (">1.0, <2", None),
            ("<1.5, <=2", None),
        ] {
            let range = VersionRange::parse(requirement).unwrap_or_else(|e| panic!("{requirement}: {e}"));
            assert_eq!(range.floor().as_deref(), floor, "floor of {requirement:?}");
            if let Some(floor) = floor {
                assert!(range.matches(floor), "{requirement} must admit its floor {floor}");
            }
        }
        // Other syntax follows the pinned parser, which refuses it before any floor exists.
        for refused in ["", ">=1.0,,<2.0", "^1.0 || ^2.0", "1.0.0 - 2.0.0", "latest"] {
            assert!(VersionRange::parse(refused).is_err(), "{refused:?}");
        }
    }

    #[test]
    fn package_paths() {
        assert!(check_package_path("src/main.mkt").is_ok());
        assert!(check_package_path("proofs/main/@example1.proof").is_ok());
        for bad in [
            "", "/etc/passwd", "../x", "src/../x", "src/./x", "src//x", "src/", "a\\b", "a:b",
            "a\0b", "..",
        ] {
            assert!(check_package_path(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn locations() {
        assert!(is_location("src/ledger.mkt:14:5"));
        for bad in ["src/ledger.mkt:0:5", "src/ledger.mkt:1", "<generated>", "../a.mkt:1:1", "a:01:1"] {
            assert!(!is_location(bad), "{bad}");
        }
    }

    #[test]
    fn obligation_ids() {
        let id = ObligationId::parse("ledger::transfer#s14.overflow.2").unwrap();
        assert_eq!(id.class(), ObligationClass::Overflow);
        assert_eq!(id.item(), "ledger::transfer");
        let d = ObligationId::parse("main::@example1#d.example.1").unwrap();
        assert_eq!(d.class(), ObligationClass::Example);
        assert_eq!(d.item(), "main::@example1");
        assert!(ObligationId::parse("m::f#s0.bounds.1").is_ok());
        for bad in [
            "ledger::transfer#overflow.1", // the pre-revision form
            "ledger::transfer#s14.overflow.0",
            "ledger::transfer#s014.overflow.1",
            "ledger::transfer#s.overflow.1",
            "ledger::transfer#x1.overflow.1",
            "ledger::transfer#s1.nonsense.1",
            "ledger::transfer#d.overflow",
            "ledger::transfer#d.overflow.1.2",
            "transfer#d.lemma.1",
            "a::b::c#d.lemma.1",
            "m::f#s4294967296.bounds.1",
            "m::f",
        ] {
            assert!(ObligationId::parse(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn class_families() {
        assert_eq!(ObligationClass::Bounds.family(), Family::MemorySafety);
        assert_eq!(ObligationClass::Shift.family(), Family::ArithmeticSafety);
        assert_eq!(ObligationClass::Lemma.family(), Family::FunctionalCorrectness);
        assert_eq!(ObligationClass::SpecWf.family(), Family::SpecWellformedness);
        assert_eq!(ObligationClass::Example.family(), Family::SpecificationEvidence);
        for c in ObligationClass::ALL {
            assert_eq!(ObligationClass::parse(c.as_str()), Some(c));
        }
    }
}
