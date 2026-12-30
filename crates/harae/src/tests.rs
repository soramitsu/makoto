//! Harae's lints on small packages checked by the real front end.

use super::*;
use makoto_front::{check_package, Options};

fn lint_files(files: &[(&str, &str)]) -> Vec<Diagnostic> {
    let bytes: Vec<(&str, &[u8])> = files.iter().map(|(p, t)| (*p, t.as_bytes())).collect();
    let out = check_package(&bytes, &Options { package: "t".into(), granted: None })
        .unwrap_or_else(|d| panic!("front end rejected the fixture: {:?}", d.iter().map(|x| format!("{} {}", x.code, x.message)).collect::<Vec<_>>()));
    let sources: Vec<Source> = out
        .program
        .files
        .iter()
        .enumerate()
        .map(|(i, p)| Source { file: FileId(i as u32), text: files.iter().find(|(q, _)| q == p).map(|(_, t)| *t).unwrap() })
        .collect();
    lint(&out.program, &sources)
}

fn codes(ds: &[Diagnostic]) -> Vec<&str> {
    ds.iter().map(|d| d.code.as_str()).collect()
}

const CLEAN_MAIN: &str = "mod m;\n\nuse m::inc;\n\nfn main()\n    uses io\n{\n    let x = inc(1);\n    print_uint(x as u64);\n}\n";
const CLEAN_IMPL: &str = "pub fn inc(x: u8) -> u8 {\n    if x == 255 {\n        return 0;\n    }\n    x + 1\n}\n";
const CLEAN_SPEC: &str = "pub fn inc(x: u8) -> u8\n    ensures x < 255 ==> result == x + 1;\n\nexample inc(1) == 2;\nexample inc(1) != 3;\n";

#[test]
fn a_clean_package_has_no_lints() {
    let ds = lint_files(&[("src/main.mkt", CLEAN_MAIN), ("src/m.mkt", CLEAN_IMPL), ("src/m.spec.mkt", CLEAN_SPEC)]);
    assert!(ds.is_empty(), "{:?}", ds.iter().map(|d| &d.message).collect::<Vec<_>>());
}

fn division_fixture(src: &str) -> Vec<Diagnostic> {
    let checked = makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2,
        &[("src/main.mkt", src.as_bytes())],
        &Options { package: "t".into(), granted: None },
        &[],
    )
    .unwrap();
    assert!(lint(&checked.program, &[]).is_empty());
    lint_with_options(&checked.program, &[], true)
}

#[test]
fn division_lint_is_opt_in_for_every_integer_width_and_both_operators() {
    for ty in IntTy::ALL.into_iter().chain(IntTy::WIDE) {
        let t = ty.name();
        let src = format!(
            "fn op(n: {t}, d: {t}) -> {t} {{ if n == 0 {{ n / d }} else {{ n % d }} }}\nfn main() {{}}"
        );
        let ds = division_fixture(&src);
        assert_eq!(codes(&ds), [RUNTIME_DIVISION, RUNTIME_DIVISION], "{t}");
        for (d, expr) in ds.iter().zip(["n / d", "n % d"]) {
            assert_eq!(&src[d.span.lo as usize..d.span.hi as usize], expr);
        }
    }
}

#[test]
fn division_lint_checks_loop_head_and_match_arms_but_skips_ghost_arithmetic() {
    let src = r#"
fn fold(x: u128, d: u128, b: bool) -> u128
    ensures result == x / 2
{
    let mut v = x;
    while v / d > 0
        invariant v % 3 < 3
        decreases v
    {
        v = match b { true => v % d, false => v / 2, };
    }
    assert v / 2 <= v;
    v
}
fn main() { let _x = fold(6, 3, true); }
"#;
    let ds = division_fixture(src);
    let spans: Vec<_> = ds.iter().map(|d| &src[d.span.lo as usize..d.span.hi as usize]).collect();
    assert_eq!(spans, ["v / d", "v % d", "v / 2"]);
}

#[test]
fn public_function_without_ensures_and_examples() {
    let spec = "pub fn inc(x: u8) -> u8;\n";
    let ds = lint_files(&[("src/main.mkt", CLEAN_MAIN), ("src/m.mkt", CLEAN_IMPL), ("src/m.spec.mkt", spec)]);
    let c = codes(&ds);
    assert!(c.contains(&PUBLIC_WITHOUT_ENSURES), "{c:?}");
    assert_eq!(c.iter().filter(|x| **x == MISSING_EXAMPLES).count(), 2, "{c:?}");
}

#[test]
fn example_polarity_is_per_callee() {
    let imp = "pub fn a() -> u8 { 1 }\npub fn b() -> u8 { 2 }\n";
    let spec = "pub fn a() -> u8;\npub fn b() -> u8;\nexample a() == 1;\nexample b() != 1;\n";
    let ds = lint_files(&[("src/main.mkt", "mod m;\nfn main() {}\n"), ("src/m.mkt", imp), ("src/m.spec.mkt", spec)]);
    let missing: Vec<_> = ds.iter().filter(|d| d.code == MISSING_EXAMPLES).map(|d| d.message.as_str()).collect();
    assert_eq!(missing, ["public function `m::a` has no negative example", "public function `m::b` has no positive example"]);
}

#[test]
fn mutable_referents_are_part_of_the_outcome() {
    let main = "fn reset(x: &mut u8) { x = 0; }\nfn main() {}\n";
    let p = check_package(&[("src/main.mkt", main.as_bytes())], &Options { package: "t".into(), granted: None }).unwrap().program;
    let f = p.fns.iter().find(|f| f.name == QName::new("main", "reset")).unwrap();
    assert!(!singleton_outcome(&p, f));
}

#[test]
fn a_singleton_outcome_needs_no_negative_example() {
    let main = "mod m;\n\nuse m::say;\n\nfn main()\n    uses io\n{\n    say();\n}\n";
    let imp = "pub fn say() {\n    println();\n}\n";
    let spec = "pub fn say()\n    uses io\n    ensures true;\n\nexample say();\n";
    let ds = lint_files(&[("src/main.mkt", main), ("src/m.mkt", imp), ("src/m.spec.mkt", spec)]);
    assert!(!codes(&ds).contains(&MISSING_EXAMPLES), "{:?}", ds);
}

#[test]
fn assume_and_axiom_are_reported_where_they_are_written() {
    let main = "fn main() {\n    let x: u8 = 1;\n    assume x == 1;\n    assert x == 1;\n}\n\naxiom silly(n: int)\n    ensures n == n;\n";
    let ds = lint_files(&[("src/main.mkt", main)]);
    let a: Vec<&Diagnostic> = ds.iter().filter(|d| d.code == ASSUMPTION).collect();
    assert_eq!(a.len(), 2, "{ds:?}");
    assert_eq!(&main[a[0].span.lo as usize..a[0].span.hi as usize], "assume");
    assert_eq!(&main[a[1].span.lo as usize..a[1].span.hi as usize], "axiom");
}

#[test]
fn keyword_substrings_in_identifiers_and_comments_are_ignored() {
    let main = "fn assume_ok() {} // axiom\nfn main() { assume_ok(); }\n";
    assert!(!codes(&lint_files(&[("src/main.mkt", main)])).contains(&ASSUMPTION));
}

#[test]
fn unused_variables_and_parameters() {
    let main = "fn f(a: u8, _b: u8, c: u8) -> u8 {\n    let unused: u8 = 3;\n    let _quiet: u8 = 4;\n    a\n}\n\nfn g(n: u8) -> u8\n    requires n > 0\n{\n    1\n}\n\nfn reset(x: &mut u8) {\n    x = 0;\n}\n\nfn main() {\n    let _r = f(1, 2, 3);\n    let _s = g(1);\n    let mut v: u8 = 5;\n    reset(&mut v);\n}\n";
    let ds = lint_files(&[("src/main.mkt", main)]);
    let unused: Vec<&str> = ds.iter().filter(|d| d.code == UNUSED).map(|d| d.message.as_str()).collect();
    assert_eq!(unused.len(), 2, "{unused:?}");
    assert!(unused.iter().any(|m| m.contains("parameter `c`")));
    assert!(unused.iter().any(|m| m.contains("variable `unused`")));
    // A parameter read only by the contract is used, and so is a `&mut` parameter that is
    // only written.
    assert!(!unused.iter().any(|m| m.contains("`n`")));
    assert!(!unused.iter().any(|m| m.contains("`x`")));
}

#[test]
fn uses_wider_than_needed() {
    let main = "fn quiet()\n    uses io\n{\n}\n\nfn main()\n    uses io\n{\n    quiet();\n    println();\n}\n";
    let ds = lint_files(&[("src/main.mkt", main)]);
    let wide: Vec<&str> = ds.iter().filter(|d| d.code == WIDE_USES).map(|d| d.message.as_str()).collect();
    assert_eq!(wide.len(), 1, "{ds:?}");
    assert!(wide[0].contains("main::quiet"));
}

#[test]
fn contradictory_requires_only_with_a_proof() {
    let main = "fn f(x: u8) -> u8\n    requires x > 3\n    requires !(x > 3)\n{\n    x\n}\n\nfn g(x: u8) -> u8\n    requires x > 3\n    requires x < 3\n{\n    x\n}\n\nfn h(x: u8) -> u8\n    requires false\n{\n    x\n}\n\nfn main() {\n}\n";
    let ds = lint_files(&[("src/main.mkt", main)]);
    let c: Vec<&str> = ds.iter().filter(|d| d.code == CONTRADICTORY_REQUIRES).map(|d| d.message.as_str()).collect();
    // f (p and !p) and h (false) are found; g's contradiction needs arithmetic, which this
    // lint does not attempt, so nothing is claimed.
    assert_eq!(c.len(), 2, "{c:?}");
    assert!(c.iter().any(|m| m.contains("main::f")));
    assert!(c.iter().any(|m| m.contains("main::h")));
    assert!(!c.iter().any(|m| m.contains("main::g")));
}

#[test]
fn repeated_and_nested_negations_report_once_per_later_clause() {
    let main = "fn f(p: bool)\n    requires !p\n    requires !p\n    requires p\n    requires !(!p)\n{ }\nfn main() {}\n";
    let ds = lint_files(&[("src/main.mkt", main)]);
    let warnings: Vec<_> = ds.iter().filter(|d| d.code == CONTRADICTORY_REQUIRES).collect();
    assert_eq!(warnings.len(), 2, "{ds:?}");
    assert!(warnings[0].span.lo >= main.find("requires p").unwrap() as u32);
    assert!(warnings[1].span.lo >= main.find("requires !(!p)").unwrap() as u32);
    assert!(warnings[0].span.lo < warnings[1].span.lo);
}

#[test]
fn output_is_sorted_and_deterministic() {
    let main = "fn f(a: u8) -> u8 {\n    assume true;\n    1\n}\n\nfn main() {\n    let _x = f(1);\n}\n";
    let a = lint_files(&[("src/main.mkt", main)]);
    let b = lint_files(&[("src/main.mkt", main)]);
    assert_eq!(a, b);
    assert!(a.windows(2).all(|w| (w[0].span.file, w[0].span.lo) <= (w[1].span.file, w[1].span.lo)));
}

#[test]
fn nested_proofs_and_loop_annotations_count_as_parameter_uses() {
    let source = r#"
        lemma observe(n:int) {}
        fn walk(a:&mut [u8], choice:Option<u8>, limit:usize, bound:usize,
                enabled:bool, expected:u8, fallback:u8, unused:u8) uses io {
            let mut i:usize=0;
            while i<a.len() invariant i<=limit decreases a.len()-i {
                match choice {
                    Some(n) => { a[i]=n; },
                    None => { if i==0 { println(); } },
                };
                i+=1;
            }
            assert forall |j in 0..bound| enabled ==> a[j]==expected by {
                if enabled {
                    match choice {
                        Some(n) => { assert n==expected by { observe(n as int); }; },
                        None => { let other=fallback as int; observe(other); },
                    }
                }
            };
        }
        fn main() {}
    "#;
    let diagnostics = lint_files(&[("src/main.mkt", source)]);
    let unused: Vec<_> = diagnostics.iter().filter(|d| d.code == UNUSED).map(|d| d.message.as_str()).collect();
    assert_eq!(unused, ["unused parameter `unused` in `main::walk`"]);
    assert!(!codes(&diagnostics).contains(&WIDE_USES));
    // The effect is charged through a loop, a match and an if. Removing the
    // innermost call makes the declaration unnecessarily broad.
    let quiet = source.replace("println();", "");
    assert!(codes(&lint_files(&[("src/main.mkt", &quiet)])).contains(&WIDE_USES));
}
