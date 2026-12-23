//! A 0.2 construct elsewhere in a program does not change how a loop is compiled.
use super::{core02::native, implementation};
use crate::{Mode, emit_library_bundle, target::Target};
use makoto_core::Program;

const KERNELS: &str = "
pub fn find(xs: &[u8], b: u8) -> usize {
    let mut i = 0usize;
    while i < xs.len() decreases xs.len() - i {
        if xs[i] == b { return i; }
        i += 1;
    }
    i
}
pub fn total(xs: &[u32]) -> u64 {
    let mut i = 0usize;
    let mut sum = 0u64;
    while i < xs.len() decreases xs.len() - i {
        sum = sum +% (xs[i] as u64);
        i += 1;
    }
    sum
}
pub fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() { return false; }
    let mut i = 0usize;
    while i < a.len() decreases a.len() - i {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    true
}
pub fn rank(a: &[u8], b: &[u8]) -> u8 {
    let mut i = 0usize;
    while i < a.len() && i < b.len() decreases a.len() - i {
        if a[i] < b[i] { return 0; }
        if a[i] > b[i] { return 2; }
        i += 1;
    }
    if i < b.len() { return 0; }
    if i < a.len() { return 2; }
    1
}
";

/// One unrelated function for each construct that selects the 0.2 conventions.
const CONSTRUCTS: [(&str, &str); 5] = [
    (
        "a wide integer",
        "pub fn extra(x: u64) -> u64 { let y = (x as u128) *% (x as u128); (y >> 64) as u64 }",
    ),
    (
        "a tuple",
        "fn two(x: u64) -> (u64, u64) { (x, x) } pub fn extra(x: u64) -> u64 { let p = two(x); p.0 }",
    ),
    (
        "a payload enum",
        "enum Shape { Dot, Line(u64) }
        pub fn extra(x: u64) -> u64 {
            let s = if x == 0 { Shape::Dot } else { Shape::Line(x) };
            match s { Shape::Dot => 0, Shape::Line(n) => n }
        }",
    ),
    (
        "an early exit",
        "pub fn extra(x: u64) -> u64 {
            let mut i = 0u64;
            while i < x decreases x - i { if i == 5 { break; } i += 1; }
            i
        }",
    ),
    (
        "a subslice",
        "fn len(p: &[u8]) -> usize { p.len() }
        pub fn extra(x: u64) -> u64 {
            let p: [u8; 8] = [1; 8];
            if x > 8 { return 0; }
            len(&p[0..(x as usize)]) as u64
        }",
    ),
];

fn program(source: &str) -> Program {
    makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2,
        &[("src/main.mkt", source.as_bytes())],
        &makoto_front::Options {
            package: "cgen-tests".into(),
            granted: None,
        },
        &[],
    )
    .unwrap_or_else(|diagnostics| panic!("{diagnostics:?}\n{source}"))
    .program
}

fn library(p: &Program) -> String {
    emit_library_bundle(p, Mode::Release, &["main".into()].into(), Target::Portable)
        .unwrap()
        .source
}

#[test]
fn an_unrelated_construct_leaves_every_loop_as_it_was() {
    let alone = program(&format!("{KERNELS}\nfn main() {{}}"));
    let expected = library(&alone);
    for (name, extra) in CONSTRUCTS {
        let p = program(&format!("{KERNELS}\n{extra}\nfn main() {{}}"));
        let c = library(&p);
        assert!(
            crate::profile::uses_02(&p) && !crate::profile::uses_02(&alone),
            "{name}"
        );
        // The 0.2 places print one more pair of parentheses.
        let text = |c: &str, p: &Program, kernel| {
            implementation(c, p, kernel)
                .replace("((*v0))", "(*v0)")
                .replace("((*v1))", "(*v1)")
        };
        for kernel in ["find", "total", "same", "rank"] {
            assert_eq!(
                text(&c, &p, kernel),
                text(&expected, &alone, kernel),
                "{name}: {kernel}"
            );
        }
        assert!(
            implementation(&c, &p, "find").contains("delimiter"),
            "{name}"
        );
        let rank = implementation(&c, &p, "rank");
        assert!(
            rank.contains("memcmp(") || rank.contains("mk_order_bytes("),
            "{name}\n{rank}"
        );
    }
}

#[test]
fn a_loop_that_uses_a_construct_keeps_its_own_lowering() {
    let cases = [
        (
            "a wide accumulator",
            "let mut s = 0u128; let mut i = 0usize; while i < xs.len() decreases xs.len() - i { s = s +% (xs[i] as u128); i += 1; } s as usize",
        ),
        (
            "an exit from the loop",
            "let mut i = 0usize; while i < xs.len() decreases xs.len() - i { if xs[i] == 7 { break; } i += 1; } i",
        ),
        (
            "a jump to the head",
            "let mut i = 0usize; while i < xs.len() decreases xs.len() - i { i += 1; if xs[i - 1] == 7 { continue; } } i",
        ),
        (
            "a tuple in the loop",
            "let mut s = 0usize; let mut i = 0usize; while i < xs.len() decreases xs.len() - i { let p = (xs[i], i); if p.0 == 7 { s = p.1; } i += 1; } s",
        ),
    ];
    for (name, body) in cases {
        let p = program(&format!(
            "pub fn shape(xs: &[u8]) -> usize {{ {body} }} fn main() {{}}"
        ));
        let f = p.fns.iter().find(|f| f.name.name == "shape").unwrap();
        let mut loops = 0;
        for stmt in f.body.as_ref().unwrap() {
            if let makoto_core::StmtKind::While { head, body, .. } = &stmt.kind {
                loops += 1;
                assert!(!crate::profile::plain_loop(&p, f, head, body), "{name}");
            }
        }
        assert_eq!(loops, 1, "{name}");
        let c = library(&p);
        let c = implementation(&c, &p, "shape");
        assert!(
            !c.contains("delimiter") && !c.contains("groups"),
            "{name}\n{c}"
        );
        assert_eq!(c.matches("for (;;)").count(), 1, "{name}\n{c}");
    }
}

/// A function that owns a big integer has one exit, which releases it.
#[test]
fn a_specialized_loop_keeps_the_exit_that_releases_big_integers() {
    let kernels = KERNELS
        .replace(") -> usize {", ") -> usize { let big: BigUint = 7BigUint;")
        .replace(") -> bool {", ") -> bool { let big: BigUint = 7BigUint;")
        .replace(") -> u8 {", ") -> u8 { let big: BigUint = 7BigUint;");
    let p = program(&format!("{kernels}\nfn main() {{}}"));
    let c = library(&p);
    for (kernel, specialized) in [
        ("find", "delimiter"),
        ("same", "mk_shared_bytes("),
        ("rank", "mk_shared_bytes("),
    ] {
        let c = implementation(&c, &p, kernel);
        assert!(c.contains(specialized), "{kernel}\n{c}");
        assert!(c.contains("mk_big_release("), "{kernel}\n{c}");
        let returns: Vec<_> = c.lines().filter(|l| l.contains("return")).collect();
        assert_eq!(returns, ["    return mk_result;"], "{kernel}\n{c}");
    }
}

/// The grouped comparison returns from code of its own, without a Core `Return`.
#[test]
fn a_grouped_comparison_returns_through_the_exit_of_its_function() {
    let kernel = |element: &str, own: &str| {
        format!(
            "pub fn same(a: &[{element}], b: &[{element}]) -> bool {{
                {own}
                if a.len() != b.len() {{ return false; }}
                let mut i = 0usize;
                while i < a.len() decreases a.len() - i {{
                    if a[i] != b[i] {{ return false; }}
                    i += 1;
                }}
                true
            }}
            fn main() {{ let wide = 1u128; }}"
        )
    };
    let returns = |c: &str| -> Vec<String> {
        let lines = c.lines().filter(|l| l.contains("return"));
        lines.map(|l| l.trim().to_owned()).collect()
    };
    for element in ["u8", "u16", "u32", "i64"] {
        for (own, leave) in [
            ("", "if (different) return 0;"),
            (
                "let big: BigUint = 7BigUint;",
                "if (different) { mk_result = 0; goto mk_exit; }",
            ),
        ] {
            let p = program(&kernel(element, own));
            // A library compares bytes with the prefix skip instead.
            let mut units = vec![crate::emit_c(&p, Mode::Release).unwrap()];
            if element != "u8" {
                units.push(library(&p));
            }
            for unit in units {
                let c = implementation(&unit, &p, "same");
                assert!(c.contains(leave), "{element}: {own}\n{c}");
                if !own.is_empty() {
                    assert_eq!(returns(&c), ["return mk_result;"], "{element}\n{c}");
                }
            }
        }
    }
}

/// The text of an inline Rust definition releases nothing.
#[test]
fn inline_rust_owns_no_value_that_needs_a_release() {
    let find = |own: &str, used: &str, effects: &str| {
        format!(
            "pub fn find(xs: &[u8], b: u8, x: u64) -> usize {effects} {{
                {own}
                let mut i = 0usize;
                while i < xs.len() decreases xs.len() - i {{
                    if xs[i] == b {{ return i; }}
                    i += 1;
                }}
                {used}
                i
            }}
            fn main() {{ let wide = 1u128; }}"
        )
    };
    let vector = "let mut held: Vec<u8> = vec_new(); vec_try_reserve(&mut held, 1);";
    for (own, used, effects, inline) in [
        ("", "", "", true),
        (
            "let big = x as BigInt;",
            "if big == 3 { return 1; }",
            "",
            false,
        ),
        (
            "let big = [x as BigUint];",
            "if big[0] == 3 { return 1; }",
            "",
            false,
        ),
        (
            "let big = Some(x as BigInt);",
            "if big == None { return 1; }",
            "",
            false,
        ),
        (
            vector,
            "if held.len() == 3 { return 1; }",
            "uses alloc",
            false,
        ),
    ] {
        let p = program(&find(own, used, effects));
        let modules = ["main".into()].into();
        let bundle = emit_library_bundle(&p, Mode::Release, &modules, Target::Portable).unwrap();
        assert_eq!(bundle.rust_inline.len(), inline as usize, "{own}");
    }
}

/// Each program prints its results, so that the checked build is the reference.
#[test]
fn executables_with_a_construct_match_their_checked_build() {
    let main = "
fn digits(n: u64) uses io { print_uint(n); println(); }
fn main() uses io {
    let mut a: [u8; 300] = [0; 300];
    let mut b: [u8; 300] = [0; 300];
    let mut w: [u32; 300] = [0; 300];
    let mut i = 0usize;
    while i < 300 decreases 300 - i {
        a[i] = (i % 251) as u8;
        b[i] = (i % 251) as u8;
        w[i] = 4294967295 - (i as u32);
        i += 1;
    }
    let mut at = 0usize;
    while at < 300 decreases 300 - at {
        b[at] = 255;
        digits(find(&a, (at % 256) as u8) as u64);
        digits(rank(&a, &b) as u64);
        digits(if same(&a, &b) { 1 } else { 0 });
        b[at] = (at % 251) as u8;
        digits(if same(&a, &b) { 1 } else { 0 });
        at += 7;
    }
    digits(total(&w));
    digits(extra(3));
}";
    for (name, extra) in CONSTRUCTS {
        let p = program(&format!("{KERNELS}\n{extra}\n{main}"));
        let run = |mode| {
            let out = native(&crate::emit_c(&p, mode).unwrap(), &[], false);
            assert!(
                out.status.success(),
                "{name}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            out.stdout
        };
        let expected = run(Mode::Checked);
        assert!(expected.len() > 200, "{name}");
        assert_eq!(run(Mode::Release), expected, "{name}");
    }
}
