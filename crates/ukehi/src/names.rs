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
//! | `U0009` | [0.2] a finite contract equation is malformed, false or cannot be checked |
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
use makoto_core::{LocalOrigin, StructDef, TypeOrigin};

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
pub const U_CONTRACT_CASE: &str = "U0009";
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
    s.strip_suffix("::call").is_some_and(is_fn_type)
}

fn is_fn_type(s: &str) -> bool {
    s.strip_prefix("{fn#")
        .and_then(|r| r.strip_suffix('}'))
        .is_some_and(|d| d.len() == 16 && d.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)))
}

fn ordinal(s: &str) -> bool {
    s.parse::<u32>().is_ok_and(|n| n.to_string() == s)
}

/// Check the token boundaries of a canonical type expression (03 §6.1). The
/// validator checks the types themselves. Use a stack, never native recursion
/// on a string taken from Core.
fn type_spelling(s: &str) -> bool {
    argument_spelling(s, false)
}

// A spec function may also have const length arguments at the outermost level.
fn argument_spelling(mut s: &str, consts: bool) -> bool {
    let mut close = Vec::new();
    loop {
        if consts && close == ['>'] && s.as_bytes().first().is_some_and(u8::is_ascii_digit) {
            let n = s.bytes().take_while(u8::is_ascii_digit).count();
            if !ordinal(&s[..n]) {
                return false;
            }
            s = &s[n..];
        } else if let Some(rest) = s.strip_prefix("()") {
            s = rest;
        } else if let Some(rest) = s.strip_prefix('(') {
            close.push(')');
            s = rest;
            continue;
        } else if let Some(rest) = s.strip_prefix('[') {
            close.push(']');
            s = rest;
            continue;
        } else {
            loop {
                let n = s.bytes().take_while(|c| c.is_ascii_alphanumeric() || *c == b'_').count();
                if !is_ident(&s[..n]) {
                    return false;
                }
                s = &s[n..];
                let Some(rest) = s.strip_prefix("::") else { break };
                s = rest;
            }
            if let Some(rest) = s.strip_prefix('<') {
                close.push('>');
                s = rest;
                continue;
            }
        }
        loop {
            let Some(end) = close.pop() else { return s.is_empty() };
            if end == ']' {
                if let Some(rest) = s.strip_prefix(';') {
                    let Some((len, tail)) = rest.split_once(']') else { return false };
                    if !ordinal(len) {
                        return false;
                    }
                    s = tail;
                    continue;
                }
            } else if let Some(rest) = s.strip_prefix(',') {
                close.push(end);
                s = rest;
                break;
            }
            let Some(rest) = s.strip_prefix(end) else { return false };
            s = rest;
        }
    }
}

/// A1 §2. A source type component can never start with a digit. The zero
/// discriminator and two hex digits per byte give every synthetic type its
/// own spelling, shared by declarations, uses, tags and payload projections.
pub(crate) fn type_component(s: &str, origin: Option<TypeOrigin>, span: Span) -> R<String> {
    let valid = match origin {
        // A struct invariant lowers to a named refinement over a private
        // structure. This reserved spelling cannot be written in source.
        None if s.starts_with("{fields#") => s.strip_prefix("{fields#")
            .and_then(|n| n.strip_suffix('}')).is_some_and(is_ident),
        None => return Ok(ident(s, "type", span)?.to_owned()),
        Some(TypeOrigin::Instance) => {
            s.split_once('<').is_some_and(|(head, _)| is_ident(head)) && type_spelling(s)
        }
        Some(TypeOrigin::Tuple) => s.starts_with('(') && s != "()" && type_spelling(s),
        Some(TypeOrigin::FnType) => is_fn_type(s),
        Some(TypeOrigin::Closure) => s.strip_suffix('}').and_then(|r| r.rsplit_once("::{closure#"))
            .is_some_and(|(item, k)| is_canonical_item(item) && ordinal(k)),
    };
    if !valid {
        return Err(Diagnostic::error(U_IDENT, span, format!("invalid synthetic type name `{}`", s.escape_debug())));
    }
    Ok(encoded_component(s))
}

/// Qualified trait members, inherent views and spec instances share the source-name namespace in Core. In
/// Lean use the same injective, digit-prefixed encoding as synthetic types.
/// An ordinary source identifier never starts with a digit.
pub(crate) fn check_spec_name(s: &str, span: Span) -> R<()> {
    let member = s.starts_with('<') && s.contains(" as ") && s.contains(">::");
    let instance = s.split_once('<').is_some_and(|(head, _)| is_ident(head)) && argument_spelling(s, true);
    // The only inherent specification method is a view. Its nominal owner
    // is exactly module::Type or module::Type<...> (03 §6.1).
    let view = s.strip_suffix("::view").and_then(|owner| owner.split_once("::")).is_some_and(|(module, ty)| {
        is_ident(module) && (is_ident(ty) || ty.split_once('<').is_some_and(|(head, _)| is_ident(head)) && type_spelling(ty))
    });
    if (member || instance || view) && is_canonical_item(s) {
        return Ok(());
    }
    ident(s, "spec function", span).map(|_| ())
}

/// A1 §2 spelling of a checked Core spec function name. Definition lookup,
/// recursion checks and substitution all use the original name. Only the
/// emitted Lean text and its name index use this encoding.
pub fn spec_spelling(s: &str) -> std::borrow::Cow<'_, str> {
    if s.contains('<') || s.ends_with("::view") {
        std::borrow::Cow::Owned(encoded_component(s))
    } else {
        std::borrow::Cow::Borrowed(s)
    }
}

pub(crate) fn spec_component(s: &str, span: Span) -> R<std::borrow::Cow<'_, str>> {
    check_spec_name(s, span)?;
    Ok(spec_spelling(s))
}

fn encoded_component(s: &str) -> String {
    use std::fmt::Write;
    let mut text = String::with_capacity(1 + 2 * s.len());
    text.push('0');
    for b in s.bytes() {
        write!(text, "{b:02x}").expect("writing to a String");
    }
    text
}

/// Tuple structs have ordinary type names, but, like anonymous tuples, their
/// fields must be exactly the decimal positions in declaration order.
pub(crate) fn field_component(s: &StructDef, i: usize, span: Span) -> R<&str> {
    let name = &s.fields.get(i).ok_or_else(|| shape(span, format!("missing field #{i}")))?.name;
    if s.origin == Some(TypeOrigin::Tuple) || s.fields[0].name == "0" {
        if *name != i.to_string() {
            return Err(Diagnostic::error(U_IDENT, span, format!("expected tuple field `{i}`")));
        }
        Ok(name)
    } else {
        ident(name, "field", span)
    }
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
    fn spec_instances_are_encoded_separately_from_source_names() {
        let mut seen = std::collections::BTreeSet::new();
        for name in ["count<u64>", "count<key::Key>", "count<[u8;2],4>", "count<Option<key::Key>>", "<u64 as cmp::Ord>::le"] {
            let spelling = spec_component(name, Span::DUMMY).unwrap();
            assert!(!is_ident(&spelling));
            assert!(is_ident(&format!("sf_{spelling}")));
            assert!(seen.insert(spelling));
        }
        assert_eq!(spec_component("count", Span::DUMMY).unwrap(), "count");
        assert_eq!(spec_component("count<key::Key>", Span::DUMMY).unwrap(), "0636f756e743c6b65793a3a4b65793e");
        for bad in ["count<>", "count<u64", "count<u64,,u8>", "count<0a>", "count<01>", "count<u8>::fake", "count<u8>\nend"] {
            assert_eq!(spec_component(bad, Span::DUMMY).unwrap_err().code, U_IDENT, "{bad}");
        }
    }

    #[test]
    fn only_qualified_nominal_views_extend_the_spec_name_alphabet() {
        assert_eq!(spec_component("view", Span::DUMMY).unwrap(), "view");
        for (name, encoded) in [
            ("main::S::view", "06d61696e3a3a533a3a76696577"),
            ("main::S<u8>::view", "06d61696e3a3a533c75383e3a3a76696577"),
            ("string::String::view", "0737472696e673a3a537472696e673a3a76696577"),
            ("collections::HashMap<string::String,Vec<u8>>::view",
             "0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577"),
        ] {
            assert_eq!(spec_component(name, Span::DUMMY).unwrap(), encoded);
            assert!(is_ident(&format!("sf_{encoded}")));
        }
        for bad in [
            "S::view", "S<u8>::view", "::S::view", "m::::view", "m::S::other", "m::S::view::view",
            "m::S<u8>::other", "m::S<u8>::view<u8>", "m::S<>::view", "m::S<u8,,u8>::view",
            "m::S<17>::view", "m::S<u8::view", "m::T\n::view", "m::T::view\nend", "m::S.aux::view",
            "m::(u8,u8)::view", "m::[u8;2]::view", "9m::S::view", "m::1S::view", "m::X::Y<u8>::view",
        ] {
            assert_eq!(spec_component(bad, Span::DUMMY).unwrap_err().code, U_IDENT, "{bad}");
        }
    }

    #[test]
    fn inherent_view_declarations_calls_and_index_share_one_spelling() {
        use crate::{emit_with_jobs, enumerate_with, Rules};
        use makoto_front::{check_linked_package_as, LanguageProfile, Options};

        for (decl, owner, encoded) in [
            ("S { n: u8 }", "S", "06d61696e3a3a533a3a76696577"),
            ("S<T> { n: T }", "S<u8>", "06d61696e3a3a533c75383e3a3a76696577"),
        ] {
            let source = format!("struct {decl}
                impl {owner} {{ spec fn view(&self) -> u8 {{ self.n }} }}
                fn main() {{ let s = S {{ n: 3 }}; assert s@ == 3; }}");
            let mut p = check_linked_package_as(
                LanguageProfile::V0_2, &[("src/main.mkt", source.as_bytes())], &Options::default(), &[],
            ).unwrap().program;
            let obs = enumerate_with(&p, Rules::V2).unwrap();
            let bundle = emit_with_jobs(&p, &obs, 1).unwrap();
            let global = format!("MakotoPkg.m_main.sf_{encoded}");
            assert!(bundle.defs.contains(&format!("def m_main.sf_{encoded} ")));
            assert!(bundle.goals.contains(&global));
            assert!(bundle.names.globals.contains(&(global, format!("main::main::{owner}::view"))));
            p.spec_fns[0].name.name = format!("main::{owner}::other");
            let errors = enumerate_with(&p, Rules::V2).unwrap_err();
            assert!(errors.iter().any(|d| d.code == U_IDENT));
        }
    }

    #[test]
    fn synthetic_components_are_disjoint_from_source_types_and_each_other() {
        use TypeOrigin::*;
        let component = |text: &str, origin| type_component(text, origin, Span::DUMMY);
        let mut seen = std::collections::BTreeSet::new();
        for (text, origin) in [
            ("Result<u64,u8>", Instance),
            ("Result<u8,u64>", Instance),
            ("Pair<prelude::Result<(),main::Error>,[u8;32]>", Instance),
            ("(u8,u64)", Tuple),
            ("foo<u8>::{closure#2}", Closure),
            ("{fn#0123456789abcdef}", FnType),
        ] {
            let encoded = component(text, Some(origin)).unwrap();
            assert!(is_ident(&format!("T_{encoded}")));
            assert!(!is_ident(&encoded));
            assert!(seen.insert(encoded));
            assert_eq!(component(text, None).unwrap_err().code, U_IDENT);
        }
        assert_eq!(component("Result_u64_u8", None).unwrap(), "Result_u64_u8");
        assert!(seen.insert(component("{fields#Range}", None).unwrap()));
        for bad in ["{fields#}", "{fields#0}", "{fields#Range}x", "{fields#R\n}"] {
            assert_eq!(component(bad, None).unwrap_err().code, U_IDENT);
        }
        for (text, origin) in [
            ("Result<>", Instance),
            ("Result<u64,,u8>", Instance),
            ("Result<u8,[u8;01]>", Instance),
            ("Result<u8,m:Q>", Instance),
            ("Result<u8,u8>\nend", Instance),
            ("Result<u8,u8>", Tuple),
            ("(u8,u64]", Tuple),
            ("foo::{closure#-1}", Closure),
            ("{fn#0123456789ABCDEF}", FnType),
        ] {
            assert_eq!(component(text, Some(origin)).unwrap_err().code, U_IDENT, "{text}");
        }
    }

    #[test]
    fn result_and_tuple_spellings_match_definitions_goals_and_native_datatypes() {
        use crate::{emit, enumerate_with, DefinitionBodies, Rules};
        use makoto_core::TypeDef;
        use makoto_front::{check_linked_package_as, LanguageProfile, Options};
        let source = br#"
            struct Pair(u8, u64);
            fn parse_len(n: u64) -> Result<u64, u8> {
                if n > 4 { Err(1) } else { Ok(n) }
            }
            fn fill(n: u64) -> Result<u64, u8> {
                let k: u64 = parse_len(n)?;
                Ok(k)
            }
            fn pair(a: u8) -> (u8, u64) ensures result.0 == a { (a, 7) }
            fn main() {
                let x = fill(9);
                let y = pair(3);
                let z = Pair(y.0, y.1);
                assert z.0 == 3;
            }
        "#;
        let mut p = check_linked_package_as(
            LanguageProfile::V0_2,
            &[("src/main.mkt", source)],
            &Options { package: "names".into(), granted: None },
            &[],
        ).unwrap().program;
        assert!(enumerate_with(&p, Rules::V1).is_err());
        let obs = enumerate_with(&p, Rules::V2).unwrap();
        let bundle = emit(&p, &obs).unwrap();
        let result = "0526573756c743c7536342c75383e";
        let tuple = "02875382c75363429";
        assert!(bundle.defs.contains(&format!("inductive m_prelude.T_{result} where")));
        assert!(bundle.defs.contains(&format!("structure m_prelude.T_{tuple} where")));
        assert!(bundle.defs.contains("structure m_main.T_Pair where\n  f_0 : Int\n  f_1 : Int"));
        assert!(bundle.defs.contains(&format!("def m_prelude.field_{result}_0_0")));
        let tag = format!("MakotoPkg.m_prelude.tag_{result}");
        let defs = DefinitionBodies::from_program(&p).unwrap();
        assert_eq!(defs.datatypes().tag_variants(&tag), Some(2));
        assert!(bundle.goals.contains(&tag), "{}", bundle.goals);
        assert!(bundle.goals.contains(".f_0"));
        assert!(!bundle.goals.contains("Result<"));
        assert!(bundle.names.globals.contains(&(
            format!("MakotoPkg.m_prelude.T_{result}.v_Ok"),
            "prelude::Result<u64,u8>::Ok".into(),
        )));
        assert!(bundle.names.globals.contains(&(
            format!("MakotoPkg.m_prelude.T_{tuple}.f_0"),
            "prelude::(u8,u64).0".into(),
        )));
        let TypeDef::Struct(pair) = &mut p.types[0] else { panic!("missing Pair") };
        pair.fields[1].name = "01".into();
        assert_eq!(crate::defs::defs_text(&p).unwrap_err().code, U_IDENT);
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
