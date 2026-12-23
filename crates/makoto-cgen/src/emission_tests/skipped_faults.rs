//! A skipped iteration must not contain an operation that can fault. A division or a shift
//! qualifies only with a constant right operand for which it is defined.
use super::implementation;
use crate::{Mode, emit_library_bundle, target::Target};

/// Whether the release library skips the common prefix of two streams. `equal` runs in every
/// iteration before the two bytes are compared, `different` only after a difference.
fn skips(ty: &str, equal: &str, different: &str) -> bool {
    let source = format!(
        "pub fn shape(p: &[u8], q: &[u8], n: usize, g: {ty}) -> usize {{
    let mut i = 0usize;
    while i < n decreases n - i {{
        {equal}
        if p[i] != q[i] {{ {different} return i; }}
        i += 1;
    }}
    i
}}
fn main() {{}}
"
    );
    let p = makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2,
        &[("src/main.mkt", source.as_bytes())],
        &makoto_front::Options {
            package: "cgen-tests".into(),
            granted: None,
        },
        &[],
    )
    .unwrap_or_else(|diagnostics| panic!("{diagnostics:?}\n{source}"))
    .program;
    let modules = ["main".into()].into();
    let c = emit_library_bundle(&p, Mode::Release, &modules, Target::Portable)
        .unwrap()
        .source;
    implementation(&c, &p, "shape").contains("mk_shared_bytes(")
}

#[test]
fn a_shift_by_the_width_or_more_is_not_skipped() {
    for (ty, shift, reason) in [
        ("u64", "g << 64", "the amount equals the width"),
        ("u64", "g >> 64", "the amount equals the width"),
        (
            "u64",
            "g <<% 64",
            "a wrapping shift still checks its amount",
        ),
        ("u32", "g >> 32", "the width is that of the left operand"),
    ] {
        let equal = format!("let y = {shift};");
        assert!(!skips(ty, &equal, ""), "{ty} {shift}: {reason}");
    }
    for (ty, shift) in [
        ("u64", "g << 63"),
        ("u64", "g >> 63"),
        ("u64", "g <<% 63"),
        ("u32", "g >> 31"),
        ("u64", "g >> 0"),
    ] {
        assert!(skips(ty, &format!("let y = {shift};"), ""), "{ty} {shift}");
    }
}

#[test]
fn a_division_that_can_overflow_is_not_skipped() {
    for (ty, division, reason) in [
        ("i64", "g / -1", "the smallest value has no negation"),
        ("i32", "g % -1", "the remainder faults with its quotient"),
    ] {
        let equal = format!("let y = {division};");
        assert!(!skips(ty, &equal, ""), "{ty} {division}: {reason}");
    }
    for (ty, division) in [
        ("i64", "g / 3"),
        ("i64", "g / 1"),
        ("i32", "g % 3"),
        ("u64", "g / 3"),
    ] {
        assert!(
            skips(ty, &format!("let y = {division};"), ""),
            "{ty} {division}"
        );
    }
}

/// The analysis does not know the range of a big integer. What follows a difference is not
/// skipped, so it can contain any operation.
#[test]
fn a_big_integer_is_divided_or_shifted_only_after_a_difference() {
    for (ty, operation) in [
        ("BigInt", "g / 3BigInt"),
        ("BigUint", "g % 3BigUint"),
        ("BigInt", "g << 3"),
        ("BigUint", "g >> 3"),
    ] {
        let operation = format!("let y = {operation};");
        assert!(!skips(ty, &operation, ""), "{ty} {operation}");
        assert!(skips(ty, "", &operation), "{ty} {operation}");
    }
}
