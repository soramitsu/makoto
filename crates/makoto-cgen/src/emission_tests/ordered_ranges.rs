//! Loops that order two byte ranges call `memcmp` in a release library. Inline Rust
//! compares the first 16 bytes itself, and any more with the library.
use super::implementation;
use crate::{Mode, emit_library_bundle, target::Target};

/// The emitted C of `shape`, the whole unit, and any inline Rust.
fn emit(source: &str, mode: Mode) -> (String, String, String) {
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
    let library = emit_library_bundle(&p, mode, &["main".into()].into(), Target::Portable).unwrap();
    (
        implementation(&library.source, &p, "shape").to_owned(),
        library.source,
        library.rust_inline.into_values().collect(),
    )
}

/// `at` is one iteration. It sees two slices of `element`, two starts and an output.
fn shape(element: &str, at: &str) -> String {
    format!(
        "pub fn shape(p: &[{element}], q: &[{element}], a: usize, b: usize, n: usize, w: &mut usize) -> usize {{
            let mut i = 0usize;
            while i < n decreases n - i {{
                {at}
                i += 1;
            }}
            1
        }}
        fn main() {{}}"
    )
}

const ORDER: &str = "if p[a + i] < q[b + i] { return 0; } if p[a + i] > q[b + i] { return 2; }";

#[test]
fn an_order_of_two_ranges_calls_memcmp_inside_the_guard() {
    let source = shape("u8", ORDER);
    let (c, unit, _) = emit(&source, Mode::Release);
    let guard = c.find("if (shared && left <= ").expect(&c);
    let order = c.find("const int order = mk_order_bytes(").expect(&c);
    let end = order + c[order..].find("\n        }\n").expect(&c);
    let around = c.find("for (;;)").expect(&c);
    assert!(guard < order && end < around, "{c}");
    // Only a difference returns, by the sign of the comparison.
    assert_eq!(c[guard..end].matches("return").count(), 1, "{c}");
    assert!(c.contains("if (order) return order < 0 ? "), "{c}");
    assert!(
        unit.contains("int mk_order_bytes(const uint8_t *a, const uint8_t *b, uint64_t n) {\n    return memcmp(a, b, n);\n}"),
        "{unit}"
    );
    let (checked, ..) = emit(&source, Mode::Checked);
    assert!(
        !checked.contains("order") && !checked.contains("memcmp"),
        "{checked}"
    );
}

#[test]
fn another_order_or_exit_does_not_call_memcmp() {
    let cases = [
        // `memcmp` compares unsigned bytes. The others also have another width.
        ("signed bytes", "i8", ORDER),
        ("16-bit elements", "u16", ORDER),
        ("32-bit elements", "u32", ORDER),
        (
            "bytes read as signed",
            "u8",
            "if (p[a + i] as i8) < (q[b + i] as i8) { return 0; }
            if (p[a + i] as i8) > (q[b + i] as i8) { return 2; }",
        ),
        // One constant is an equality, which needs no order.
        (
            "one constant",
            "u8",
            "if p[a + i] < q[b + i] { return 0; } if p[a + i] > q[b + i] { return 0; }",
        ),
        // The loop leaves with a value that depends on where the ranges differ.
        ("a position", "u8", "if p[a + i] != q[b + i] { return i; }"),
        (
            "an order and a position",
            "u8",
            "if p[a + i] < q[b + i] { return 0; } if p[a + i] > q[b + i] { return i; }",
        ),
        // The store must see the cursor of the difference.
        (
            "a store before the exit",
            "u8",
            "if p[a + i] < q[b + i] { w = i; return 0; } if p[a + i] > q[b + i] { return 2; }",
        ),
        // Equal ranges would leave the loop, or a difference would stay in it.
        (
            "an exit on equality",
            "u8",
            "if p[a + i] <= q[b + i] { return 0; } if p[a + i] > q[b + i] { return 2; }",
        ),
        (
            "a difference that continues",
            "u8",
            "if p[a + i] < q[b + i] { return 0; }",
        ),
        // The order of the second byte pair decides before that of the first.
        (
            "ranges read backwards",
            "u8",
            "if p[a - i] < q[b - i] { return 0; } if p[a - i] > q[b - i] { return 2; }",
        ),
    ];
    for (name, element, at) in cases {
        let (c, _, inline) = emit(&shape(element, at), Mode::Release);
        assert!(
            !c.contains("mk_order_bytes(") && !c.contains("memcmp("),
            "{name}\n{c}"
        );
        assert!(c.contains("for (;;)"), "{name}\n{c}");
        assert!(!inline.contains(".cmp(b)"), "{name}\n{inline}");
        // An equality compares the same bytes, but has no order to return.
        assert_eq!(
            inline.contains("fn first<"),
            name == "one constant",
            "{name}\n{inline}"
        );
        // Another element type has no inline form at all.
        assert_eq!(inline.is_empty(), element != "u8", "{name}");
    }
}

#[test]
fn inline_rust_orders_sixteen_bytes_before_it_calls_the_library() {
    let (_, _, inline) = emit(&shape("u8", ORDER), Mode::Release);
    let steps = [
        ".get(v",
        "if let Some((a, b)) = ranges",
        "let (x, y, a, b) = first(a, b);",
        "if x != y { return if x < y { 0usize } else { 2usize }; }",
        "if !a.is_empty()",
        "let order = a.cmp(b);",
        "loop {",
    ];
    let mut at = 0;
    for step in steps {
        at += inline[at..]
            .find(step)
            .unwrap_or_else(|| panic!("{step}\n{inline}"));
    }
    // Nothing before the source loop can panic, and all of it is safe Rust.
    let skip = &inline[..at];
    assert!(
        !skip.contains("unwrap") && !skip.contains("expect(") && !inline.contains("unsafe"),
        "{inline}"
    );
}
