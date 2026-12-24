//! `v[i] = e` checks `i` before it evaluates `e` (ch. 01 §6.2). If `e` replaces `v` by a
//! shorter vector and then indexes it, the second bounds check must not make `i` valid
//! again: every obligation of these programs is provable, yet the assignment would write past
//! the end of the new storage. The front end's Core is refused before any proof is used.

mod common;

use common::*;

const MANIFEST: &str = "[package]\nname = \"stale\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n[toolchain]\nmakoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"\n\n[capabilities]\nalloc = true\n";

fn program(value: &str) -> String {
    format!(
        r#"fn replace(v: &mut Vec<u64>, w: Vec<u64>, at: usize) {{
    if at < v.len() && w.len() > 0 {{
        v[at] = {value};
    }}
}}

fn main() uses alloc {{
    let mut v: Vec<u64> = vec_new();
    let mut w: Vec<u64> = vec_new();
    let a: bool = vec_try_reserve(&mut v, 512);
    let b: bool = vec_try_reserve(&mut w, 1);
    if a && b {{
        let mut i: usize = 0;
        while i < 500 && v.len() < vec_capacity(&v)
            decreases 500 - (i as int)
        {{
            vec_push(&mut v, 7);
            i += 1;
        }}
        if w.len() < vec_capacity(&w) {{
            vec_push(&mut w, 1);
            replace(&mut v, w, 450);
        }}
    }}
}}
"#
    )
}

fn package(value: &str) -> Dir {
    let d = Dir::new("stale-index");
    std::fs::create_dir_all(d.path().join("src")).unwrap();
    std::fs::write(d.path().join("Kamotsu.toml"), MANIFEST).unwrap();
    std::fs::write(d.path().join("src/main.mkt"), program(value)).unwrap();
    d
}

#[test]
fn a_replaced_vector_is_never_written_at_an_index_checked_before() {
    for value in [
        // One new check on every path of the right-hand side.
        "if v[at] == 7 { v = w; if v.len() > 0 { v[0] } else { v[at] } } else { 9 }",
        // No new check.
        "if v[at] == 7 { v = w; 5 } else { 9 }",
    ] {
        let d = package(value);
        for args in [
            &["check"][..],
            &["build"],
            &["build", "--release", "--native-proofs", "--unreviewed"],
            &["build", "--release", "--lean-proofs", "--unreviewed"],
            &["run"],
        ] {
            let r = kamotsu_without_lean(d.path(), args);
            assert_eq!(r.code, 1, "{args:?}: {}", r.summary());
            let why = r.messages_of("E0668");
            assert!(why.len() == 1 && why[0].starts_with("the part of `v` used here"), "{args:?}: {}", r.summary());
            assert!(r.messages_of("E0890").is_empty(), "{args:?}: {}", r.summary());
            assert!(!d.path().join("target/debug/stale").exists() && !d.path().join("target/release").exists());
        }
    }
}

#[test]
fn an_unchanged_vector_keeps_its_checked_index() {
    let d = package("if v[at] == 7 { v[0] = 3; v[0] } else { 9 }");
    let r = kamotsu_without_lean(d.path(), &["check"]);
    assert_eq!(r.code, 0, "{}", r.summary());
}

fn payload(body: &str) -> Dir {
    let d = Dir::new("payload-write");
    std::fs::create_dir_all(d.path().join("src")).unwrap();
    std::fs::write(d.path().join("Kamotsu.toml"), MANIFEST).unwrap();
    let source = format!(
        r#"struct Low {{ n: u64 }} invariant |w| w.n < 10
struct Cell {{ v: Vec<u64>, low: Low }}

fn act(o: &mut [Option<Cell>; 2], i: usize, j: usize, c: bool) {{
    if i < 2 && j < 2 {{
        match o[i] {{
            Some(x) => {{ {body} }},
            None => {{}},
        }}
    }}
}}

fn main() {{}}
"#
    );
    std::fs::write(d.path().join("src/main.mkt"), source).unwrap();
    d
}

/// The left side of an assignment names the payload of `o[i]` before the right side empties
/// `o[j]`. With `i == j` the payload is gone and its storage is freed.
#[test]
fn a_payload_is_not_written_after_an_equal_index_may_have_emptied_it() {
    for body in [
        "if 0 < x.v.len() { x.v[0] = if c { o[j] = None; 3 } else { 4 }; }",
        "x.v = if c { o[j] = None; vec_new() } else { vec_new() };",
        "x.low.n = if c { o[i] = None; 3 } else { 4 };",
    ] {
        let d = payload(body);
        for args in [&["check"][..], &["build"], &["build", "--release", "--native-proofs", "--unreviewed"]] {
            let r = kamotsu_without_lean(d.path(), args);
            assert_eq!(r.code, 1, "{body}: {}", r.summary());
            let why = r.messages_of("E0668");
            assert!(!why.is_empty() && why.iter().all(|m| m.starts_with("the part of `o` used here")), "{body}: {}", r.summary());
            assert!(r.messages_of("E0890").is_empty(), "{body}: {}", r.summary());
        }
    }
}

#[test]
fn a_write_through_a_payload_binding_keeps_its_refinements() {
    for body in [
        "if 0 < x.v.len() { x.v[0] = 3; }",
        "x.v = vec_new();",
        "if j != i && 0 < x.v.len() { x.v[0] = 4; o[j] = None; }",
    ] {
        let r = kamotsu_without_lean(payload(body).path(), &["check"]);
        assert_eq!(r.code, 0, "{body}: {}", r.summary());
    }
    // A later statement needs a proof that the payload is still there.
    let r = kamotsu_without_lean(payload("o[j] = None; if c { x.v = vec_new(); }").path(), &["check"]);
    assert_eq!(r.code, 1, "{}", r.summary());
    let open = r.messages_of("K0201");
    assert!(open.len() == 1 && open[0].contains("(variant)"), "{open:?}");
    // The invariant of the component below the payload is an obligation of the store.
    let r = kamotsu_without_lean(payload("x.low.n = 10;").path(), &["check"]);
    assert_eq!(r.code, 1, "{}", r.summary());
    let open = r.messages_of("K0201");
    assert!(open.len() == 1 && open[0].contains("(refinement)") && open[0].contains("this store keeps"), "{open:?}");
}
