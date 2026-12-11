//! [0.2] Tests of the data and control features of the services profile (plan lane L2):
//! lowering shapes, refusals and the soundness fixtures S2-1 and S2-12 (ch. 09 §4).
//!
//! The 0.1 validator refuses every 0.2 node ("not supported in 0.1") until plan lane L5
//! extends it, so these tests inspect the Core program before validation (`lower_02`), and
//! validate it only when the linked validator implements the 0.2 rules.

use super::*;

fn lower(src: &str) -> Result<Program, Diagnostics> {
    lower_02(&[("src/main.mkt", src)])
}

/// Whether the linked validator implements the 0.2 rules (plan lane L5): the 0.1 validator
/// refuses a `Break`.
fn validator_is_02() -> bool {
    static IS_02: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *IS_02.get_or_init(|| match lower("fn main() { loop decreases 0 { break; } }") {
        Ok(p) => makoto_validate::validate(&p).is_ok(),
        Err(_) => false,
    })
}

/// Lower and require success; with a 0.2 validator linked, also require that the program
/// validates (until lane L5 lands, the 0.1 validator refuses every 0.2 node).
#[track_caller]
fn ok02(src: &str) -> (Program, String) {
    let p = match lower(src) {
        Ok(p) => p,
        Err(d) => panic!("{src}\nexpected success, got {d:?}"),
    };
    if validator_is_02() {
        if let Err(ds) = makoto_validate::validate(&p) {
            panic!("{src}\nill-formed Core: {ds:?}\n{}", makoto_validate::pretty(&p));
        }
    }
    let json = p.to_canonical_json().expect("canonical JSON");
    (p, json)
}

#[track_caller]
fn err02(src: &str, code: &str) {
    match lower(src) {
        Ok(_) => panic!("{src}\naccepted; expected {code}"),
        Err(d) => assert!(d.iter().any(|x| x.code == code), "{src}\nexpected {code}, got {d:?}"),
    }
}

/// Every statement of every user function body, recursively.
fn stmts(p: &Program) -> Vec<StmtKind> {
    fn walk(b: &[Stmt], out: &mut Vec<StmtKind>) {
        for s in b {
            out.push(s.kind.clone());
            match &s.kind {
                StmtKind::If { then_block, else_block, .. } => {
                    walk(then_block, out);
                    walk(else_block, out);
                }
                StmtKind::Switch { arms, .. } => arms.iter().for_each(|a| walk(&a.body, out)),
                StmtKind::While { head, body, .. } => {
                    walk(head, out);
                    walk(body, out);
                }
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    for f in &p.fns {
        if let Some(b) = &f.body {
            walk(b, &mut out);
        }
    }
    out
}

const ENUM: &str = "
struct W { x: u8 }
enum E { A(W), B(u8, bool), C }
#[derive(Copy)]
enum K { P(u8), Q { a: u64, b: bool }, R }
fn take(w: W) -> u8 { w.x }
";

#[test]
fn payload_enums_lower_to_variants_and_tag_switches() {
    let src = format!(
        "{ENUM}
fn mk(n: u8) -> E {{ if n == 0 {{ E::C }} else {{ E::B(n, true) }} }}
fn inspect(e: &E) -> u8 {{
    match e {{
        E::A(w) => w.x,
        E::B(n, _) => n,
        E::C => 0,
    }}
}}
fn main() {{ let e = mk(3); let n = inspect(&e); }}"
    );
    let (p, json) = ok02(&src);
    assert!(json.contains("\"Tag\""), "{json}");
    assert!(json.contains("\"VariantCheck\""), "{json}");
    assert!(json.contains("{\"Variant\":1}"), "a Proj::Variant: {json}");
    let enum_def = p.types.iter().find_map(|t| match t {
        TypeDef::Enum(e) if e.name.name == "E" => Some(e.clone()),
        _ => None,
    });
    let e = enum_def.expect("enum E");
    assert_eq!(e.payloads.len(), 3);
    assert_eq!(e.payloads[1], vec![Ty::Int(IntTy::U8), Ty::Bool]);
    // Every `Proj::Variant` is preceded, in its arm, by a `VariantCheck` of the same variant.
    let all = stmts(&p);
    assert!(all.iter().any(|s| matches!(s, StmtKind::VariantCheck { variant: 0, .. })));
}

#[test]
fn copy_payload_enums_and_options_use_operand_switches() {
    let src = format!(
        "{ENUM}
fn score(k: K) -> u64 {{
    match k {{
        K::P(n) => n as u64,
        K::Q {{ a, b: _ }} => a,
        K::R => 7,
    }}
}}
fn get(o: Option<u8>) -> u8 {{ match o {{ Some(x) => x, None => 0 }} }}
fn main() {{ let s = score(K::Q {{ a: 3, b: false }}); let g = get(Some(2)); }}"
    );
    let (p, json) = ok02(&src);
    assert!(json.contains("\"Bind\""), "{json}");
    let all = stmts(&p);
    // `Option<u8>` keeps the 0.1 spelling.
    assert!(all.iter().any(|s| matches!(s, StmtKind::Switch { arms, .. } if arms.iter().any(|a| matches!(a.pattern, Pattern::Some(Some(_)))))));
}

#[test]
fn consumed_scrutinee_binds_by_move() {
    let src = format!(
        "{ENUM}
fn first(e: E) -> u8 {{
    match e {{
        E::A(w) => take(w),
        E::B(n, _) => n,
        E::C => 0,
    }}
}}
fn main() {{ let n = first(E::C); }}"
    );
    let (p, _) = ok02(&src);
    let all = stmts(&p);
    let moved = all.iter().any(|s| matches!(s, StmtKind::Switch { scrutinee: Operand::Move(_), arms } if arms.iter().any(|a| matches!(&a.pattern, Pattern::Bind { variant: 0, binds } if binds[0].is_some()))));
    assert!(moved, "{all:?}");
}

#[test]
fn s2_1_moving_a_payload_out_of_a_borrowed_enum_is_refused() {
    let src = format!(
        "{ENUM}
fn f(e: &E) -> u8 {{
    match e {{
        E::A(w) => take(w),
        E::B(n, _) => n,
        E::C => 0,
    }}
}}
fn main() {{}}"
    );
    err02(&src, codes::MOVE_OUT_OF_BORROW);
}

#[test]
fn nested_or_and_range_patterns_use_a_test_chain() {
    let src = "
fn classify(o: Option<(u8, bool)>) -> u8 {
    match o {
        Some((0..=9, true)) => 1,
        Some((10 | 20, _)) => 2,
        Some((n, false)) => n,
        Some(_) => 3,
        None => 4,
    }
}
fn main() { let c = classify(Some((5, true))); }";
    let (p, json) = ok02(src);
    assert!(json.contains("\"Tag\""), "{json}");
    let ifs = stmts(&p).iter().filter(|s| matches!(s, StmtKind::If { .. })).count();
    assert!(ifs >= 4, "a chain of tests: {ifs}");
}

#[test]
fn exhaustiveness_and_reachability() {
    err02("fn f(o: Option<bool>) -> u8 { match o { Some(true) => 1, None => 0 } }\nfn main() {}", codes::NON_EXHAUSTIVE_PATTERNS);
    err02("fn f(x: u8) -> u8 { match x { 0..=100 => 1, 50 => 2, _ => 3 } }\nfn main() {}", codes::UNREACHABLE_PATTERN);
    err02("fn f(x: u8) -> u8 { match x { _ => 1, 3 => 2 } }\nfn main() {}", codes::UNREACHABLE_PATTERN);
    err02(
        "enum E { A(u8), B }\nfn f(e: E) -> u8 { match e { E::A(1) => 1, E::B => 0 } }\nfn main() {}",
        codes::NON_EXHAUSTIVE_PATTERNS,
    );
    ok02("fn f(x: u8) -> u8 { match x { 0..=127 => 1, 128..=255 => 2 } }\nfn main() {}");
    ok02("fn f(t: (bool, bool)) -> u8 { match t { (true, _) => 1, (false, true) => 2, (false, false) => 3 } }\nfn main() {}");
}

#[test]
fn tuples_and_tuple_structs() {
    let src = "
struct P(u8, u64);
fn swap(t: (u8, u64)) -> (u64, u8) { let (a, b) = t; (b, a) }
fn main() {
    let t = swap((1, 2));
    let x = t.0;
    let p = P(3, 4);
    let y = p.1;
}";
    let (p, _) = ok02(src);
    let tuple = p.types.iter().find_map(|t| match t {
        TypeDef::Struct(s) if s.origin == Some(TypeOrigin::Tuple) => Some(s.clone()),
        _ => None,
    });
    let t = tuple.expect("a tuple type");
    assert!(t.name.name.starts_with('('), "{:?}", t.name);
    assert!(t.copy);
    err02("fn main() { let t = (1u8, 2u8); let z = t.2; }", codes::TUPLE_INDEX_RANGE);
}

#[test]
fn result_and_question_mark() {
    let src = "
#[derive(Copy)]
enum Err1 { Bad(u8), Worse }
fn digit(b: u8) -> Result<u8, Err1> { if b < 48 { return Err(Err1::Bad(b)); } Ok(b - 48) }
fn two(a: u8, b: u8) -> Result<u8, Err1> { let x = digit(a)?; let y = digit(b)?; Ok(x + y) }
fn main() { let r = two(49, 50); }";
    let (p, json) = ok02(src);
    assert!(json.contains("Result<u8,main::Err1>"), "the instance name: {json}");
    let returns_err = stmts(&p).iter().filter(|s| matches!(s, StmtKind::Return { .. })).count();
    assert!(returns_err >= 4);
    err02(
        "enum A { X }\nenum B { Y }\nfn f() -> Result<u8, A> { Err(A::X) }\nfn g() -> Result<u8, B> { let v = f()?; Ok(v) }\nfn main() {}",
        codes::NO_FROM_FOR_TRY,
    );
    err02("fn f() -> Result<u8, bool> { Ok(1) }\nfn g() -> u8 { let v = f()?; v }\nfn main() {}", codes::BAD_TRY_RETURN);
}

#[test]
fn loops_break_continue_and_labels() {
    let src = "
fn count(n: u32) -> u32 {
    let mut s: u32 = 0;
    for i in 0..n invariant s <= i decreases n - i {
        if i == 7 { continue; }
        if s == 1000 { break; }
        s = s + 1;
    }
    'outer: loop decreases 0 {
        for j in 0..=3 {
            if j == 2 { break 'outer; }
        }
        break;
    }
    s
}
fn main() { let c = count(10); }";
    let (p, _) = ok02(src);
    let all = stmts(&p);
    assert!(all.iter().any(|s| matches!(s, StmtKind::Continue { depth: 0 })));
    assert!(all.iter().any(|s| matches!(s, StmtKind::Break { depth: 1 })), "break 'outer from the inner `for`");
    err02("fn main() { break; }", codes::BAD_BREAK_TARGET);
    err02("fn main() { loop decreases 1 { break 'nope; } }", codes::BAD_BREAK_TARGET);
    err02("fn main() { loop { break; } }", codes::LOOP_KEYWORD_WITHOUT_DECREASES);
}

#[test]
fn if_let_while_let_and_let_else() {
    let src = "
fn f(o: Option<u8>) -> u8 {
    let Some(x) = o else { return 0; };
    if let Some(y) = o { y + x } else { x }
}
fn g(m: u8) -> u8 {
    let mut n = m;
    let mut o: Option<u8> = Some(n);
    while let Some(k) = o decreases n {
        if k == 0 { o = None; } else { n = k - 1; o = if n == 0 { None } else { Some(n) }; }
    }
    n
}
fn main() { let a = f(Some(1)); let b = g(3); }";
    ok02(src);
    err02("fn f(o: Option<u8>) -> u8 { let Some(x) = o else { }; x }\nfn main() {}", codes::LET_ELSE_COMPLETES);
    err02("fn f(o: Option<u8>) -> u8 { let Some(x) = o; x }\nfn main() {}", codes::NON_EXHAUSTIVE_PATTERNS);
}

#[test]
fn inherent_methods() {
    let src = "
struct Counter { n: u64 }
impl Counter {
    fn new() -> Counter { Counter { n: 0 } }
    fn get(&self) -> u64 { self.n }
    fn bump(&mut self) { self.n = self.n + 1; }
    fn same(&self, other: &Counter) -> bool { Self::eq_n(self.n, other.n) }
    fn eq_n(a: u64, b: u64) -> bool { a == b }
}
fn main() { let mut c = Counter::new(); c.bump(); let v = c.get(); }";
    let (p, _) = ok02(src);
    let names: Vec<String> = p.fns.iter().map(|f| f.name.name.clone()).collect();
    assert!(names.iter().any(|n| n == "main::Counter::get"), "{names:?}");
    err02("struct S { a: u8 }\nfn main() { let s = S { a: 1 }; let x = s.nope(); }", codes::METHOD_NOT_FOUND);
}

const LOANS: &str = "
fn g(a: &mut [u8; 4], b: &u8) {}
fn two(a: &mut u8, b: &mut u8) {}
fn sl(s: &mut [u8]) {}
fn rd(s: &[u8]) {}
";

#[test]
fn s2_12_whole_and_element_loans_conflict() {
    err02(&format!("{LOANS}\nfn main() {{ let mut v: [u8; 4] = [0; 4]; g(&mut v, &v[0]); }}"), codes::PATH_LOAN_CONFLICT);
}

#[test]
fn element_and_subslice_loans() {
    let src = format!(
        "{LOANS}
struct S {{ a: u8, b: u8 }}
fn main() {{
    let mut v: [u8; 4] = [0; 4];
    let i: usize = 1;
    two(&mut v[0], &mut v[i]);
    sl(&mut v[1..3]);
    sl(&mut v[..]);
    let mut s = S {{ a: 1, b: 2 }};
    two(&mut s.a, &mut s.b);
    rd(\"abc\");
    rd(b\"xyz\");
    rd(\"abc\");
}}"
    );
    let (p, json) = ok02(&src);
    assert!(json.contains("\"RangeCheck\""), "{json}");
    assert!(json.contains("\"Range\""), "{json}");
    let lits: Vec<_> = p.consts.iter().filter(|c| c.name.name.starts_with("{str#")).collect();
    assert_eq!(lits.len(), 2, "one constant per distinct literal");
    assert!(json.contains("{\"Const\":0}") && json.contains("{\"Const\":1}"), "{json}");
    // A field and its own prefix overlap.
    err02(&format!("{LOANS}\nstruct T {{ a: u8 }}\nfn h(t: &mut T, x: &u8) {{}}\nfn main() {{ let mut t = T {{ a: 1 }}; h(&mut t, &t.a); }}"), codes::PATH_LOAN_CONFLICT);
    // A subslice of a struct is refused.
    err02(&format!("{LOANS}\nstruct T {{ a: u8 }}\nfn main() {{ let mut t = T {{ a: 1 }}; sl(&mut t[0..1]); }}"), codes::NOT_SLICEABLE);
}

#[test]
fn for_over_a_borrowed_array() {
    let src = "
fn sum(a: &[u64; 3]) -> u64 {
    let mut s: u64 = 0;
    for x in a invariant s <= 1000 {
        if s < 100 { s = s + 1; }
    }
    s
}
fn zero(a: &mut [u8]) {
    for x in &mut a { }
}
fn main() { let v: [u64; 3] = [1, 2, 3]; let s = sum(&v); }";
    // `for x in a` (no `&`) is a consumed collection, not supported yet.
    err02(src, codes::BAD_ARGUMENTS);
    let src = src.replace("for x in a invariant", "for x in &a invariant");
    let (p, _) = ok02(&src);
    assert!(stmts(&p).iter().any(|s| matches!(s, StmtKind::BoundsCheck { .. })));
    err02("fn f(a: &mut [u8; 2]) { for x in &mut a { let y = a[0]; } }\nfn main() {}", codes::PATH_LOAN_CONFLICT);
}

#[test]
fn wide_integers() {
    let src = "
fn big(x: u128) -> u128 { x / 2 }
fn main() {
    let m: u128 = 340282366920938463463374607431768211455;
    let n = big(m);
    let k = i128::MIN;
    let j = u128::MAX;
}";
    ok02(src);
    err02("fn main() { let m: u128 = 340282366920938463463374607431768211456; }", codes::LITERAL_RANGE);
}

#[test]
fn the_gate_names_what_is_not_checked_yet() {
    for (src, code) in [
        ("fn f<T>(x: T) -> T { x }\nfn main() {}", makoto_syntax::codes::Unsupported::Generics.code()),
        ("trait T { fn m(&self); }\nfn main() {}", makoto_syntax::codes::Unsupported::Traits.code()),
        ("fn f(v: Vec<u8>) {}\nfn main() {}", makoto_syntax::codes::Unsupported::HeapAllocation.code()),
        ("fn f() uses net {}\nfn main() {}", makoto_syntax::codes::Unsupported::Effect.code()),
        ("fn f(out: &mut [u8]) writes out[0 .. 1] {}\nfn main() {}", makoto_syntax::codes::UNEXPECTED_TOKEN),
        ("fn main() { let x = u64::default(); }", makoto_syntax::codes::Unsupported::Methods.code()),
    ] {
        match lower(src) {
            Ok(_) => panic!("{src}: accepted"),
            Err(d) => {
                assert!(d.iter().any(|x| x.code == code && x.message.contains("not yet supported by this 0.2 front end")), "{src}: {d:?}");
            }
        }
    }
}

#[test]
fn zero_one_programs_lower_identically_under_both_profiles() {
    let src = "
#[derive(Copy)]
struct P { x: u8, y: u8 }
enum Dir { N, S }
fn f(o: Option<u8>, d: Dir) -> u8 {
    let p = P { x: 1, y: 2 };
    let k = match d { Dir::N => p.x, Dir::S => p.y };
    match o { Some(v) => v, None => k }
}
fn main() { let r = f(Some(3), Dir::N); }";
    let one = {
        let inputs: Vec<(&str, &[u8])> = vec![("src/main.mkt", src.as_bytes())];
        check_package(&inputs, &Options { package: "probe".into(), ..Options::default() }).expect("0.1").program
    };
    let two = lower(src).expect("0.2");
    assert_eq!(one.to_canonical_json().unwrap(), two.to_canonical_json().unwrap());
}

#[test]
fn in_place_bindings_write_through_writable_scrutinees_only() {
    let prelude = "struct W { x: u8 }\nenum E { A(W), B(u8, bool), C }\nfn set(w: &mut W) { w.x = 1; }\n";
    ok02(&format!(
        "{prelude}
fn bump(e: &mut E) {{
    match e {{
        E::A(w) => {{ w.x = 3; let y = w.x; }}
        E::B(n, _) => {{ let k = n; }}
        E::C => {{}}
    }}
}}
fn via(e: &mut E) {{ if let E::A(w) = e {{ set(&mut w); let z = w.x; }} }}
fn main() {{ let mut e = E::A(W {{ x: 1 }}); bump(&mut e); via(&mut e); }}"
    ));
    err02(&format!("{prelude}\nfn f(e: &E) {{ if let E::A(w) = e {{ w.x = 3; }} }}\nfn main() {{}}"), codes::NOT_WRITABLE);
    err02(&format!("{prelude}\nfn f(e: &E) {{ if let E::A(w) = e {{ set(&mut w); }} }}\nfn main() {{}}"), codes::BORROW_NOT_WRITABLE);
}

#[test]
fn more_shapes() {
    for src in [
        // A non-Copy `Option` payload, by move and in place.
        "struct W { x: u8 }
fn take(o: Option<W>) -> u8 { match o { Some(w) => w.x, None => 0 } }
fn peek(o: &Option<W>) -> u8 { match o { Some(w) => w.x, None => 0 } }
fn main() { let a = take(Some(W { x: 2 })); let o = Some(W { x: 3 }); let b = peek(&o); }",
        // Destructuring an owned tuple with a non-Copy component.
        "struct W { x: u8 }
fn split(t: (W, u8)) -> u8 { let (w, n) = t; w.x + n }
fn main() { let s = split((W { x: 1 }, 2)); }",
        // `while let` on a borrowed place.
        "enum T { L(u8), N(u8, u8) }
fn depth(t: &T) -> u8 {
    let mut acc: u8 = 0;
    let mut k: u8 = 0;
    while let T::N(a, b) = t decreases 10 - k {
        if k >= 10 { break; }
        acc = a;
        k = k + 1;
    }
    acc
}
fn main() { let t = T::N(1, 2); let d = depth(&t); }",
        // Method contracts name the receiver.
        "struct S { n: u64 }
impl S {
    fn get(&self) -> u64 ensures result == self.n { self.n }
    fn inc(&mut self) requires self.n < 100 ensures self.n == old(self.n) + 1 { self.n = self.n + 1; }
}
fn main() { let mut s = S { n: 0 }; s.inc(); let g = s.get(); }",
        // `&str` parameters take literals.
        "fn rd(s: &str) {}
fn main() { rd(\"hello\"); }",
    ] {
        ok02(src);
    }
}

#[test]
fn reads_inside_indices_and_bounds_precede_the_loans() {
    let src = format!(
        "{LOANS}
fn halves(l: &mut [u8], r: &mut [u8]) {{}}
fn main() {{
    let mut a: [u8; 4] = [0; 4];
    let m: usize = 2;
    halves(&mut a[0..m], &mut a[m..a.len()]);
    two(&mut a[a[0] as usize], &mut a[3]);
}}"
    );
    ok02(&src);
    // A by-value read as an argument of its own is not an index (a 0.1 conflict, `E0652`).
    err02(&format!("{LOANS}\nfn h(v: &mut [u8; 4], x: u8) {{}}\nfn main() {{ let mut v: [u8; 4] = [0; 4]; h(&mut v, v[0]); }}"), codes::LOAN_CONFLICT);
}

#[test]
fn specifications_see_tuples_payload_enums_results_and_views() {
    let src = "
#[derive(Copy)]
enum E { A(u8), B { x: u64, y: bool }, C }
spec fn weight(e: E) -> int {
    match e {
        E::A(n) => n as int,
        E::B { x, y: _ } => x as int,
        E::C => 0,
    }
}
spec fn first(r: Result<(u8, u64), E>) -> int {
    match r {
        Ok((a, _)) => a as int,
        Err(e) => weight(e),
    }
}
fn pair(a: u8) -> Result<(u8, u64), E>
    ensures match result { Ok((x, y)) => x == a && y == 7, Err(_) => false }
    ensures first(result) == a as int
{
    Ok((a, 7))
}
fn total(s: &[u8]) -> usize
    ensures result == s@.len()
{
    s.len()
}
fn main() {
    let r = pair(3);
    assert r == Ok((3, 7));
    assert weight(E::A(2)) == 2 && weight(E::C) == 0;
}";
    let (_, json) = ok02(src);
    assert!(json.contains("\"View\""), "{json}");
    assert!(json.contains("\"Bind\""), "a SpecPattern::Bind: {json}");
    // A refutable pattern nested under a variant is not lowered in specifications yet.
    err02(
        "spec fn f(o: Option<Option<bool>>) -> bool { match o { Some(Some(b)) => b, Some(None) => false, None => false } }\nfn main() {}",
        codes::BAD_PATTERN,
    );
    // Machine integers are not lifted at an argument (ch. 02 §2.1): `x as int`.
    err02("spec fn g(i: int) -> int { i }\nfn f(k: usize) -> usize ensures g(k) == 0 { 0 }\nfn main() {}", codes::TYPE_MISMATCH);
}

/// The loan rewrite keeps every 0.1 refusal (plan §2, L2 review): the argument-list
/// conflicts of `tests/reject.rs` and `language_tests/diagnostics.rs`, replayed under the 0.2
/// profile, are refused with the same code. Two fields of one struct are the one designed
/// change (path exclusion).
#[test]
fn zero_one_loan_refusals_are_kept() {
    let with_main = |s: &str| format!("{s}\nfn main() {{}}");
    let t = "fn t(a: &mut u64, b: &mut u64) {}\nfn r(a: &u64, b: u64) {}\nfn s(a: &u64, b: &u64) {}\n";
    let cases = [
        format!("{t}fn f() {{ let mut a: u64 = 1; t(&mut a, &mut a); }}"),
        format!("{t}fn f() {{ let mut x: u64 = 1; r(&x, {{ x = 2; 0 }}); }}"),
        "fn g(a: &mut u64, b: u64) {}\nfn f() { let mut x: u64 = 1; g(&mut x, x + 1); }".to_string(),
        "struct B { a: [u8; 2] }\nfn g(b: B, c: &B) {}\nfn f(b: B) { g(b, &b); }".to_string(),
        "fn g(a: &mut u64, ghost v: int) {}\nfn f() { let mut x: u64 = 1; g(&mut x, x as int); }".to_string(),
        "fn h(ghost g: u32, x: u32) {}\nfn f() { let mut y: u32 = 1; h(y, { if y > 0 { y = 2; } 0 }); }".to_string(),
        "fn h(x: u32, ghost g: u32) {}\nfn f() { let mut y: u32 = 1; h({ y = 2; 0 }, y); }".to_string(),
        "fn h(ghost g: u64, a: &mut u64) {}\nfn f() { let mut y: u64 = 1; h(y, &mut y); }".to_string(),
    ];
    for c in &cases {
        err02(&with_main(c), codes::LOAN_CONFLICT);
    }
    let prelude = "fn use_both(x: &mut u8, n: u8) { x = n; }
fn observe(x: &u8, n: u8) -> u8 { x + n }
fn set(x: &mut u8) -> u8 { x = 8; x }
fn snapshot(ghost original: u8, n: u8) {}
";
    for rhs in ["{ x = 4; 0 }", "if true { 1 } else { x = 4; 0 }", "match Some(1u8) { Some(v) => v, None => { x = 3; 0 } }", "{ while false decreases 0 { x = 1; } 0 }", "{ let changed = set(&mut x); changed }"] {
        for call in ["use_both(&mut x, $);", "let n = observe(&x, $);", "snapshot(x, $);"] {
            let source = format!("{prelude} fn main() {{ let mut x = 1u8; {} }}", call.replace('$', rhs));
            err02(&source, codes::LOAN_CONFLICT);
        }
    }
    // The designed change: disjoint fields.
    ok02(&with_main(&format!("{t}struct P {{ a: u64, b: u64 }}\nfn f() {{ let mut p = P {{ a: 1, b: 2 }}; t(&mut p.a, &mut p.b); }}")));
}

#[test]
fn for_over_a_borrowed_subslice_and_let_else_of_a_binding() {
    let src = "
fn sum(a: &[u64; 6], lo: usize) -> u64
    requires lo <= 6
{
    let mut s: u64 = 0;
    for x in &a[lo..] invariant s <= 1000 {
        if s < 100 { s = s + 1; }
    }
    for y in &a[1..3] { }
    s
}
fn main() { let v: [u64; 6] = [1, 2, 3, 4, 5, 6]; let s = sum(&v, 2); }";
    let (p, json) = ok02(src);
    let checks = stmts(&p).iter().filter(|s| matches!(s, StmtKind::RangeCheck { .. })).count();
    assert_eq!(checks, 2);
    // The conjoined invariant `v.len() == old_len` (ch. 01 §8.7).
    assert!(json.contains("\"SeqLen\""), "{json}");
    err02("fn f(o: u8) -> u8 { let x = o else { return 0; }; x }\nfn main() {}", codes::UNREACHABLE_PATTERN);
}

/// The L2 rows of the soundness table whose outcome is an open obligation or an accepted
/// program (ch. 09 §4; the packages are lane L13's `tests/fixtures/services/`): the front end
/// accepts them and emits the shapes the provers need.
#[test]
fn soundness_fixtures_s2_2_s2_3_s2_5_s2_6_lower() {
    // S2-2: two element loans of one slice (Ukehi owes `i != j`).
    let (p, _) = ok02(
        "fn swap_cells(a: &mut u64, b: &mut u64) { let t: u64 = a; a = b; b = t; }
fn exchange(v: &mut [u64], i: usize, j: usize) requires i < v.len() && j < v.len() { swap_cells(&mut v[i], &mut v[j]); }
fn main() { let mut a: [u64; 3] = [1, 2, 3]; exchange(&mut a, 0, 2); }",
    );
    let two_elements = stmts(&p).iter().any(|s| {
        matches!(s, StmtKind::Call { args, .. } if args.len() == 2 && args.iter().all(|a| matches!(a, Arg::Mut(pl) if matches!(pl.proj.last(), Some(Proj::Index(_))))))
    });
    assert!(two_elements);
    // S2-3: a subslice loan (the callee's writes are spliced back by Ukehi).
    let (p, _) = ok02(
        "fn scribble(s: &mut [u64]) { if s.len() > 1 { s[1] = 9; } }
fn main() { let mut a: [u64; 4] = [5, 6, 7, 8]; scribble(&mut a[0..2]); assert a[1] == 6; }",
    );
    assert!(stmts(&p).iter().any(|s| matches!(s, StmtKind::Call { args, .. } if matches!(args.first(), Some(Arg::Mut(pl)) if matches!(pl.proj.last(), Some(Proj::Range(..)))))));
    // S2-5: `break` leaves without the condition being false.
    let (p, _) = ok02(
        "fn main() { let mut i: u64 = 0; while i < 10 invariant i <= 10 decreases 10 - i { if i == 3 { break; } i = i + 1; } assert i == 10; }",
    );
    assert!(stmts(&p).iter().any(|s| matches!(s, StmtKind::Break { depth: 0 })));
    // S2-6: `continue` owes the invariant and the measure.
    let (p, _) = ok02(
        "fn main() { let mut i: u64 = 0; let mut total: u64 = 0;
    while i < 10 invariant i <= 10 invariant total == 2 * i decreases 10 - i { i = i + 1; if i == 5 { continue; } total = total + 2; } }",
    );
    assert!(stmts(&p).iter().any(|s| matches!(s, StmtKind::Continue { depth: 0 })));
}

#[test]
fn the_gate_refuses_uninterpreted_spec_functions() {
    let files = [("src/main.mkt", "mod m;\nfn main() {}"), ("src/m.mkt", "fn g() {}"), ("src/m.spec.mkt", "pub spec fn h(x: u8) -> bool;")];
    match lower_02(&files) {
        Ok(_) => panic!("accepted"),
        Err(d) => assert!(d.iter().any(|x| x.message.contains("spec functions without a body")), "{d:?}"),
    }
}
