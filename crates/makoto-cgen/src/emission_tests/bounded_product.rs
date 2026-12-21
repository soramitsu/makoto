use super::{program, rust_inline::run};
use crate::{emit_library_bundle, target::Target, Mode};

const SOURCE: &str = r#"
fn difference(a: u8, b: u8, p: u8) -> u8 {
    if b == 0 { return 0; }
    let m = if a < b { a } else { b - 1 };
    if m > p { m - p } else { 0 }
}
pub fn spare(a: u8, b: u8, x: u8, y: u8) -> u8 {
    if x == 0 || x > 8 || y == 0 || y > 8 { return 0; }
    let product = (x - 1) *% y;
    difference(a, b, product)
}
"#;

fn emit(source: &str) -> (String, String) {
    let p = program(&format!("{source} fn main() {{}}"));
    let bundle =
        |mode| emit_library_bundle(&p, mode, &["main".into()].into(), Target::Portable).unwrap();
    assert!(bundle(Mode::Checked).rust_inline.is_empty());
    bundle(Mode::Release).rust_inline.pop_first().unwrap()
}

#[test]
fn require_both_bounds_and_exact_subtraction() {
    for (from, to) in [
        ("x == 0", "x == 1"),
        ("x > 8", "x >= 8"),
        ("y == 0", "y == 1"),
        ("y > 8", "y > 4"),
        ("> 8", "> 7"),
        ("||", "&&"),
        ("x - 1", "x - 2"),
        ("*% y", "*% x"),
        ("*% y", "* y"),
        ("difference(a, b,", "difference(b, a,"),
        ("b == 0", "a == 0"),
        ("a < b", "a <= b"),
        ("b - 1", "b - 2"),
        ("m > p", "a > p"),
        ("m - p", "m - a"),
        ("else { 0 }", "else { 1 }"),
        ("return 0;", "return 1;"),
        ("u8", "i8"),
    ] {
        let changed = SOURCE.replace(from, to);
        assert_ne!(changed, SOURCE);
        assert!(!emit(&changed).1.contains("let indices"), "{changed}");
    }
}

#[test]
fn compiled_bounded_product_preserves_limits_and_wrapping() {
    let (small, def) = emit(SOURCE);
    assert!(def.contains("indices < 8"), "{def}");
    let (wrap, overflow) = emit(&SOURCE.replace("> 8", "> 128").replace("spare", "wrap"));
    assert!(overflow.contains("indices < 128"));
    let (large, wide) = emit(&SOURCE.replace("u8", "u64").replace("spare", "large"));
    assert!(wide.contains("indices < 8"));
    run(
        "bounded-product",
        &format!(
            r#"
    {def}
    {overflow}
    {wide}
    fn main() {{
        for x in 0..=255u8 {{
            for y in 0..=255u8 {{
                let p = x.wrapping_sub(1).wrapping_mul(y);
                for a in [0,1,p,p.wrapping_add(1),255] {{
                    for b in [0,1,a,a.wrapping_add(1),p.wrapping_add(2),255] {{
                        let want = |n| if x>0 && x<=n && y>0 && y<=n {{
                            a.min(b.saturating_sub(1)).saturating_sub(p)
                        }} else {{0}};
                        assert_eq!({small}(a,b,x,y),want(8));
                        assert_eq!({wrap}(a,b,x,y),want(128));
                    }}
                }}
            }}
        }}
        let edges=[0u64,1,2,7,8,9,56,57,58,1<<63,u64::MAX-1,u64::MAX];
        for x in edges {{ for y in edges {{ for a in edges {{ for b in edges {{
            let want = if (1..=8).contains(&x) && (1..=8).contains(&y) {{
                a.min(b.saturating_sub(1)).saturating_sub((x-1)*y)
            }} else {{0}};
            assert_eq!({large}(a,b,x,y),want);
        }} }} }} }}
    }}
    "#
        ),
    );
}
