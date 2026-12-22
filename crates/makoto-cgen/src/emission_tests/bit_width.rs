use super::{core02::native, function, program};
use crate::{emit_library_bundle, target::Target, Mode};

const SOURCE: &str = r#"
pub fn size(x: u64) -> u64 {
    let mut n = x;
    let mut count: u64 = 0;
    while n > 0 invariant count <= 64 decreases n {
        if count == 64 { return 64; }
        n = n / 2;
        count += 1;
    }
    count
}
fn main() {}
"#;

#[test]
fn only_complete_unsigned_halving_counts_become_leading_zero_counts() {
    let emit = |s: &str, mode| {
        emit_library_bundle(&program(s), mode, &["main".into()].into(), Target::Portable).unwrap()
    };
    let checked = emit(SOURCE, Mode::Checked);
    assert!(!checked.source.contains("__builtin_clzll"));
    assert!(checked.rust_inline.is_empty());
    for (a, b) in [
        ("u64", "i64"),
        ("n > 0", "n > 1"),
        ("n / 2", "n / 3"),
        ("count += 1", "count += 2"),
        ("count == 64", "count == 32"),
        ("return 64", "return 0"),
        ("    count\n", "    n\n"),
    ] {
        let bundle = emit(&SOURCE.replace(a, b), Mode::Release);
        assert!(!bundle.source.contains("__builtin_clzll"), "{b}");
        assert!(
            !bundle
                .rust_inline
                .values()
                .next()
                .unwrap()
                .contains("leading_zeros"),
            "{b}"
        );
    }
}

#[test]
fn bit_width_matches_halving_in_rust_and_both_c_paths() {
    let types = [
        ("u8", 8),
        ("u16", 16),
        ("u32", 32),
        ("u64", 64),
        ("usize", 64),
    ];
    let mut source = String::new();
    for (ty, bits) in types {
        source.push_str(
            &SOURCE
                .replace("fn main() {}", "")
                .replace("fn size(", &format!("fn size_{ty}("))
                .replace("u64", ty)
                .replace(" 64", &format!(" {bits}")),
        );
    }
    source.push_str("fn main() {}");
    let p = program(&source);
    let bundle =
        emit_library_bundle(&p, Mode::Release, &["main".into()].into(), Target::Portable).unwrap();
    let mut c = bundle.source;
    assert_eq!(c.matches("__builtin_clzll").count(), types.len());
    c.push_str("\nint main(void) {\n");
    let mut rust = String::from("fn main() {\n");
    for (ty, bits) in types {
        let name = format!("size_{ty}");
        let id = function(&p, &name).0;
        c.push_str(&format!(
            r#"
            if (mk_fn{id}(0) || mk_fn{id}(UINT{bits}_MAX) != {bits}) abort();
            for (unsigned i = 0; i < {bits}; ++i) {{
                uint64_t x = UINT64_C(1) << i;
                if (mk_fn{id}(x) != i+1 || mk_fn{id}(x-1) != i) abort();
            }}
        "#
        ));
        let (symbol, definition) = bundle
            .rust_inline
            .iter()
            .find(|(k, _)| k.ends_with(&name))
            .unwrap();
        assert!(definition.contains("leading_zeros"));
        rust.push_str(&format!(
            r#"
            {definition}
            assert_eq!({symbol}({ty}::MAX), {bits});
            for i in 0..{bits} {{
                let x: {ty} = 1 << i;
                assert_eq!({symbol}(x), i + 1);
                assert_eq!({symbol}(x - 1), i);
            }}
        "#
        ));
    }
    rust.push('}');
    super::rust_inline::run("width", &rust);
    c.push_str("return 0; }\n");
    let fallback = c.replace("ULLONG_MAX == UINT64_MAX", "0");
    assert_ne!(fallback, c);
    for src in [&c, &fallback] {
        let run = native(src, &[], cfg!(unix));
        assert!(
            run.status.success(),
            "{}",
            String::from_utf8_lossy(&run.stderr)
        );
    }
}
