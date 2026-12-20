use super::{program, rust_inline::run};
use crate::{emit_library_bundle, target::Target, Mode};

const ORD: &str = r#"
pub fn index(x: i64, y: i64) -> u32 {
    if x < y { 1 } else if x == y { 2 } else { 3 }
}
"#;
const FOLD: &str = r#"
pub fn key(x: u8, y: u8) -> u8 {
    let a = if x < 128 { 127 - x } else { x };
    let b = if y < 128 { 127 - y } else { y };
    if a < b { 0 } else if a == b { 1 } else { 2 }
}
"#;
const PICK: &str = r#"
fn bump(x: u64) -> u64 { x +% 1 }
pub fn pick(x: u64, b: u64, c: u64, out: &mut u64) -> u32 {
    let a = bump(x);
    if a <= b && a <= c {
        out = a;
        return 0;
    }
    if b <= c {
        out = b;
        return 1;
    }
    out = c;
    2
}
"#;

fn definition(source: &str) -> (String, String) {
    let p = program(&format!("{source} fn main() {{}}"));
    let emit =
        |mode| emit_library_bundle(&p, mode, &["main".into()].into(), Target::Portable).unwrap();
    assert!(emit(Mode::Checked).rust_inline.is_empty());
    let mut entries = emit(Mode::Release).rust_inline;
    assert_eq!(entries.len(), 1);
    entries.pop_first().unwrap()
}

#[test]
fn compiled_ranks_and_stable_argmin_match_independent_oracles() {
    let mut rust = String::new();
    for (code, source, marker) in [
        ("index", ORD, "v0.cmp(&v1)"),
        ("key", FOLD, "v1.cmp(&v0)"),
        ("pick", PICK, "best.1"),
    ] {
        let (name, def) = definition(source);
        assert!(def.contains(marker), "{def}");
        rust.push_str(&def);
        rust.push_str(&format!("\nuse {name} as {code};\n"));
    }
    rust.push_str(
        r#"
fn main() {
    let values = [i64::MIN, -1, 0, 1, i64::MAX];
    for x in values {
        for y in values {
            assert_eq!(index(x, y), if x < y { 1 } else if x == y { 2 } else { 3 });
        }
    }
    let map = |x: u8| if x < 128 { 127 - x } else { x };
    for x in 0..=u8::MAX {
        for y in 0..=u8::MAX {
            assert_eq!(key(x, y), (map(x).cmp(&map(y)) as i8 + 1) as u8);
        }
    }
    let costs = [0, 1, 2, u64::MAX - 1, u64::MAX];
    for a in costs {
        for b in costs {
            for c in costs {
                let values = [a, b, c];
                let min = *values.iter().min().unwrap();
                let first = values.iter().position(|v| *v == min).unwrap();
                let mut out = 42;
                let tag = pick(a.wrapping_sub(1), b, c, &mut out);
                assert_eq!((tag as usize, out), (first, min));
            }
        }
    }
}
"#,
    );
    run("scalar-order", &rust);
}

#[test]
fn different_splits_ranks_guards_and_outputs_keep_their_original_blocks() {
    for (source, marker, changes) in [
        (
            ORD,
            ".cmp(",
            &[
                ("x < y", "x <= y"),
                ("x == y", "x != y"),
                ("{ 3 }", "{ 4 }"),
            ][..],
        ),
        (
            FOLD,
            ".cmp(",
            &[
                ("x < 128", "x < 127"),
                ("127 - y", "128 - y"),
                ("else { y }", "else { x }"),
                ("a == b", "x == b"),
                ("{ 0 }", "{ 2 }"),
            ][..],
        ),
        (
            PICK,
            "best.1",
            &[
                ("a <= b", "a < b"),
                ("a <= c", "b <= c"),
                ("b <= c", "b < c"),
                ("&&", "||"),
                ("out = a", "out = c"),
                ("out = c", "out = b"),
                ("return 1", "return 0"),
                ("out = b;", "out = b; out = c;"),
            ][..],
        ),
    ] {
        for &(from, to) in changes {
            let changed = source.replace(from, to);
            assert_ne!(source, changed);
            let (_, def) = definition(&changed);
            assert!(!def.contains(marker), "{changed}\n{def}");
        }
    }
}
