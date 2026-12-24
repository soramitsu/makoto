//! [0.2] Tests of the data and control features of the services profile (plan lane L2):
//! lowering shapes, refusals and the soundness fixtures S2-1 and S2-12 (ch. 09 §4).
//!
//! The 0.1 validator refuses every 0.2 node ("not supported in 0.1") until plan lane L5
//! extends it, so these tests inspect the Core program before validation (`lower_02`), and
//! validate it only when the linked validator implements the 0.2 rules.

use super::*;

mod alloc_result;
mod big_integers;
mod boxed_examples;
mod collections;
mod constant_functions;
mod contract_model;
mod linear;

fn lower(src: &str) -> Result<Program, Diagnostics> {
    lower_02(&[("src/main.mkt", src)])
}

#[test]
fn grouped_imports_are_equivalent_to_separate_imports() {
    let check = |imports: &str| {
        // Keep executable spans identical in the two Core programs.
        let main = format!("mod pantry; fn main() -> u8 {{ count(MILK) }} {imports}");
        let pantry = "pub const MILK: u8 = 2; pub fn count(x: u8) -> u8 { x }";
        lower_02(&[("src/main.mkt", &main), ("src/pantry.mkt", pantry)]).unwrap()
    };
    let separate = check("use pantry::count; use pantry::MILK;");
    let grouped = check("use pantry::{count, MILK,};");
    assert_eq!(separate.to_canonical_json().unwrap(), grouped.to_canonical_json().unwrap());
}

#[test]
fn grouped_imports_check_each_name_at_its_own_span() {
    let pantry = "pub const MILK: u8 = 2; const HIDDEN: u8 = 3;";
    for (imports, name, code) in [
        ("use pantry::{MILK, MILK};", "MILK", codes::DUPLICATE_DEFINITION),
        ("use pantry::MILK; use pantry::{MILK};", "MILK", codes::DUPLICATE_DEFINITION),
        ("use pantry::{MILK, HIDDEN};", "HIDDEN", codes::PRIVATE_ITEM),
        ("use pantry::{MILK, GONE};", "GONE", codes::BAD_IMPORT),
    ] {
        let main = format!("mod pantry; {imports} fn main() {{}}");
        let errors = lower_02(&[("src/main.mkt", &main), ("src/pantry.mkt", pantry)]).unwrap_err();
        let expected = main.rfind(name).unwrap() as u32;
        assert!(errors.iter().any(|d| d.code == code && d.span.lo == expected), "{main}: {errors:?}");
    }
    let spec = "use pantry::{MILK};";
    let errors = lower_02(&[("src/main.mkt", "mod pantry; fn main() {}"), ("src/main.spec.mkt", spec), ("src/pantry.mkt", pantry)]).unwrap_err();
    assert!(errors.iter().any(|d| d.code == codes::SPEC_FILE_REFERENCE), "{errors:?}");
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
fn payload_enum_moves_are_checked_before_core_copy_lowering() {
    let decl = "enum Value { Number(u8) }";
    let src = format!("{decl}
fn value() -> Value {{ Value::Number(7) }}
fn pass(v: Value) -> Value {{ v }}
fn pack(v: Value) -> Option<Value> {{ Some(pass(v)) }}
fn unpack(x: Option<Value>) -> Value {{ match x {{ Some(v) => v, None => value() }} }}
fn array(a: [Value; 1]) -> [Value; 1] {{ a }}
fn main() {{ let v = unpack(pack(value())); let a = array([v]); }}");
    let (mut p, _) = ok02(&src);
    assert!(stmts(&p).iter().any(|s| matches!(s,
        StmtKind::Switch { scrutinee: Operand::Copy(_), arms }
            if arms.iter().any(|a| matches!(a.pattern, Pattern::Some(Some(_)))))));
    let pass = p.fns.iter_mut().find(|f| f.name.name == "pass").unwrap();
    let ret = &mut pass.body.as_mut().unwrap().last_mut().unwrap().kind;
    let StmtKind::Return { value: Some(Operand::Copy(id)) } = ret else { panic!("{ret:?}") };
    *ret = StmtKind::Return { value: Some(Operand::Move(*id)) };
    assert!(makoto_validate::validate(&p).unwrap_err().iter().any(|d| d.code == makoto_validate::validate::E_EXEC_TYPING));

    let reuse = "fn twice(x: Value) -> Value { let y = x; x } fn main() {}";
    err02(&format!("{decl} {reuse}"), codes::USE_AFTER_MOVE);
    err02(&format!("{decl} fn take(x: &Value) -> Value {{ x }} fn main() {{}}"), codes::MOVE_OUT_OF_PLACE);
    ok02(&format!("#[derive(Copy)] {decl} {reuse}"));
    let (owned, _) = ok02("struct W { x: u8 } enum E { Wrap(W) } fn pass(x: E) -> E { x } fn main() {}");
    assert!(stmts(&owned).iter().any(|s| matches!(s, StmtKind::Return { value: Some(Operand::Move(_)) })));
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

/// Regression (E0907 surfaced as E0890): a `loop` that no `break` leaves ends its path. The
/// front end follows it with `Unreachable`, so the unused false edge of the Core `While` does
/// not reach the end of the body. A `loop` with a `break` gets none.
#[test]
fn loop_without_break_ends_the_path() {
    for src in [
        "partial fn main() -> u8 uses io { loop { print_str(\"x\"); } }",
        "partial fn main() { let mut i: u8 = 0; loop { i = 0; } }",
        "partial fn f(c: bool) -> u8 { if c { loop {} } return 1; }\npartial fn main() -> u8 { f(false) }",
        "partial fn spin() -> u8 { loop { continue; } }\npartial fn main() -> u8 { spin() }",
        "partial fn first(n: u8) -> u8 { let mut i: u8 = 0; loop { if i == n { return i; } i = i + 1; } }\npartial fn main() -> u8 { first(3) }",
        "partial fn f(c: bool) -> u8 { if c { loop {} } else { return 1; } }\npartial fn main() -> u8 { f(false) }",
        "fn g(n: u8) -> u8 { let mut k: u8 = n; loop decreases k { if k == 0 { return 7; } k = k - 1; } }\nfn main() -> u8 { g(2) }",
        // The websocket lane's report: a unit helper left only by `return;`.
        "partial fn spin(x: u64) { let mut n: u64 = x; loop { if n == 0 { return; } n = n - 1; } }\npartial fn main() { spin(5); }",
    ] {
        let (p, _) = ok02(src);
        let all = stmts(&p);
        let w = all.iter().position(|s| matches!(s, StmtKind::While { .. })).unwrap();
        let after = all[w + 1..].iter().position(|s| matches!(s, StmtKind::Unreachable));
        assert!(after.is_some(), "{src}\nno `Unreachable` after the loop");
    }
    // A loop left by `break` continues normally and gets no `Unreachable`.
    let (p, _) = ok02("partial fn main() -> u8 { let mut i: u8 = 0; loop { if i == 3 { break; } i = i + 1; } i }");
    assert!(!stmts(&p).iter().any(|s| matches!(s, StmtKind::Unreachable)));
    // Code after a loop without `break` stays an error (E0735), as before.
    err02("partial fn main() -> u8 { loop {} 0 }", codes::UNREACHABLE_CODE);
}

/// D-212: `#[clear_registers]` is recorded on the function in Core (and so in the Core
/// digest), omitted when absent, and allowed on a recursive function. 0.1 refuses it.
#[test]
fn clear_registers_is_recorded_in_core() {
    let src = "#[clear_registers] fn secret(x: u64, depth: u8) -> u64 decreases depth { if depth > 0 { return secret(x, depth - 1); } x ^ 7 }\nfn main() -> u8 { let y: u64 = secret(3, 1); if y == 4 { 0 } else { 1 } }";
    let (p, json) = ok02(src);
    let marked: Vec<_> = p.fns.iter().filter(|f| f.clear_registers).map(|f| f.name.to_string()).collect();
    assert_eq!(marked, ["main::secret"]);
    assert_eq!(json.matches("\"clear_registers\":true").count(), 1);
    let (_, plain) = ok02(&src.replace("#[clear_registers] ", ""));
    assert!(!plain.contains("clear_registers"));
    assert_ne!(json, plain);
    err02("#[clear_registers] #[inline(always)] fn f() {}\nfn main() { f(); }", makoto_syntax::codes::BAD_ATTRIBUTE);
    let refused = crate::check_package(&[("src/main.mkt", src.as_bytes())], &crate::Options { package: "t".into(), granted: None });
    assert!(refused.is_err_and(|d| d.iter().any(|x| x.code == makoto_syntax::codes::BAD_ATTRIBUTE)));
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

#[test]
fn inherent_contracts_keep_distinct_review_and_reference_names() {
    let spec = "
pub enum A { First }
pub enum B { Second }
pub fn code() -> u8 ensures result == 0;
impl A { pub fn code(&self) -> u8 ensures result == 1; }
impl B { pub fn code(&self) -> u8 ensures result == 2; }
example code() == 0;
example A::code(A::First) == 1;
example B::code(B::Second) == 2;";
    let body = "
impl B { pub fn code(&self) -> u8 { 2 } }
impl A { pub fn code(&self) -> u8 { 1 } }
pub fn code() -> u8 { 0 }";
    let options = Options { package: "probe".into(), ..Options::default() };
    let check = |spec: &str, body: &str| {
        let files = [
            ("src/main.mkt", b"mod data; fn main() {}".as_slice()),
            ("src/data.spec.mkt", spec.as_bytes()),
            ("src/data.mkt", body.as_bytes()),
        ];
        check_linked_package_as(LanguageProfile::V0_2, &files, &options, &[])
    };
    let out = check(spec, body).unwrap();
    let names = ["code", "data::A::code", "data::B::code"].map(|name| QName::new("data", name));
    assert_eq!(out.public_contracts, BTreeMap::from(names.clone().map(|name| (name, true))));
    assert!(out.public_without_contract.is_empty());
    assert_eq!(out.examples.iter().map(|e| &e.callee_name).collect::<Vec<_>>(), names.each_ref());
    for name in &names {
        assert_eq!(out.references.items.iter().filter(|item| item.name == *name).count(), 1);
        let observations = out.references.references.iter().filter(|r| {
            r.site == refs::Site::Example && out.references.items[r.target].name == *name
        });
        assert_eq!(observations.count(), 1);
        assert!(out.surface.declarations[name].spec_defined);
    }
    let owners = BTreeMap::from([("main".into(), "probe".into()), ("data".into(), "probe".into())]);
    surface::compare(&out.surface, &owners, &out.surface, &owners).unwrap();
    let mismatch = check(spec, &body.replacen("&self", "&mut self", 1)).unwrap_err();
    assert!(mismatch.iter().any(|d| d.code == codes::DECL_MISMATCH));
}

#[test]
fn spec_examples_cannot_observe_an_implementation_only_method() {
    let options = Options { package: "probe".into(), ..Options::default() };
    let check = |spec: &str| {
        let files = [
            ("src/main.mkt", b"mod data; fn main() {}".as_slice()),
            ("src/data.spec.mkt", spec.as_bytes()),
            ("src/data.mkt", b"impl A {
                fn code(&self) -> u8 ensures result == 1 { 1 }
                fn read(&self) -> u8 { self.code() }
            }".as_slice()),
        ];
        check_linked_package_as(LanguageProfile::V0_2, &files, &options, &[])
    };
    // A private helper is still usable through the implicit loan of self.
    check("pub enum A { First }").unwrap();
    let errors = check("pub enum A { First } example A::code(A::First) == 1;").unwrap_err();
    assert_eq!(errors.iter().filter(|d| d.code == codes::SPEC_FILE_REFERENCE).count(), 1);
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
        ("struct Pair<T> { a: T, b: T }\nfn main() {}", makoto_syntax::codes::Unsupported::Generics.code()),
        ("trait T<A> { fn m(&self); }\nfn main() {}", makoto_syntax::codes::Unsupported::Traits.code()),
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

/// The validator refuses a use whose check may no longer hold. When the program itself runs
/// the change between the check and the use, that is a source error, once per use, and not a
/// defect of the front end.
#[test]
fn a_change_between_a_check_and_its_use_is_a_source_error() {
    for (body, root) in [
        ("if i < v.len() { v[i] = { v = w; 1 }; }", "v"),
        ("if i < v.len() { v[i] += { v = w; 1 }; }", "v"),
        ("match o[0] { Some(p) => { p.n = { o[i % 2] = None; 2 }; }, None => {} }", "o"),
    ] {
        let src = format!("struct P {{ n: u64 }}\nfn f(v: &mut Vec<u64>, w: Vec<u64>, o: &mut [Option<P>; 2], i: usize) {{ {body} }}\nfn main() {{}}");
        let files = [("src/main.mkt", src.as_bytes())];
        let d = crate::check_linked_package_as(crate::LanguageProfile::V0_2, &files, &crate::Options::default(), &[]).unwrap_err();
        let found: Vec<_> = d.iter().map(|x| (x.code.as_str(), x.message.contains(&format!("the part of `{root}` used here")))).collect();
        assert_eq!(found, [(crate::codes::CHECK_LAPSED, true)], "{body}: {d:?}");
    }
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
    ok02("spec fn f(o: Option<Option<bool>>) -> bool { match o { Some(Some(b)) => b, Some(None) => false, None => false } }\nfn main() {}");
    // Machine integers are not lifted at an argument (ch. 02 §2.1): `x as int`.
    err02("spec fn g(i: int) -> int { i }\nfn f(k: usize) -> usize ensures g(k) == 0 { 0 }\nfn main() {}", codes::TYPE_MISMATCH);
}

#[test]
fn spec_owner_fields_preserve_the_receiver_and_the_declared_field_type() {
    let src = r#"
struct Node {
    depth: u64,
    rest: Option<Box<Node>>,
} invariant |n| match n.rest {
    Some(r) => r.depth < n.depth,
    None => true,
}
spec fn depth_of(u: Option<Box<Node>>) -> int {
    match u { Some(n) => n.depth + 1, None => 0 }
}
spec fn depth(n: Box<Node>) -> u64 { n.depth }
spec fn nested(n: Shared<Box<Node>>) -> u64 { n.depth }
spec fn last(p: Box<(u8, bool)>) -> bool { p.1 }
fn main() uses alloc {
    let opt = box_try_new(Node { depth: 7, rest: None });
    match opt {
        Some(n) => {
            assert n.depth == 7;
            let value = *n;
            assert value.depth == 7;
        }
        None => {}
    }
}"#;
    let p = lower(src).unwrap();
    makoto_validate::validate(&p).unwrap();
    let index = p.spec_fns.iter().position(|f| f.name.name == "depth").unwrap();
    let SpecKind::Field(base, 0) = &p.spec_fns[index].body.kind else { panic!() };
    assert!(matches!(base.ty, Ty::Box(_)));
    assert_eq!(p.spec_fns[index].body.ty, Ty::Int(IntTy::U64));
    let f = &p.spec_fns[index];
    let label = makoto_validate::pretty::local(&f.locals, f.params[0]);
    assert_eq!(makoto_validate::pretty::spec(&p, &f.locals, &f.body), format!("{label}.depth"));
    let interp = makoto_interp::Interpreter::new(&p).unwrap();
    let entry = interp.run_entry(&mut Vec::new()).unwrap();
    assert!(entry.run.contracts_ok() && entry.run.unknown.is_empty());

    for fault in ["index", "result", "cell"] {
        let mut bad = p.clone();
        let f = &mut bad.spec_fns[index];
        let SpecKind::Field(base, k) = &mut f.body.kind else { panic!() };
        match fault {
            "index" => *k = 2,
            "result" => {
                f.body.ty = Ty::Bool;
                f.ret = Ty::Bool;
            }
            _ => {
                let cell = Ty::Mutex(Box::new(base.ty.spec_field_base().clone()));
                f.locals[f.params[0].index()].ty = cell.clone();
                base.ty = cell;
            }
        }
        let ds = makoto_validate::validate(&bad).unwrap_err();
        assert!(ds.iter().any(|d| d.code == "E0903"), "{fault}: {ds:?}");
    }
}

#[test]
fn spec_owner_fields_preserve_visibility_and_reject_non_records() {
    let d = lower_02(&[
        ("src/main.mkt", "mod m; spec fn read(b: Box<m::Record>) -> bool { b.flag } fn main() {}"),
        ("src/m.mkt", "pub struct Record { flag: bool }"),
    ]).unwrap_err();
    assert!(d.iter().any(|x| x.code == codes::PRIVATE_FIELD), "{d:?}");
    err02("spec fn read(b: Box<u8>) -> bool { b.flag } fn main() {}", codes::BAD_PROJECTION);
    err02("struct R { x: bool } spec fn read(b: Box<R>) -> R { b } fn main() {}", codes::TYPE_MISMATCH);
}

#[test]
fn qualified_patterns_observe_struct_shape_and_visibility() {
    let source = "mod m; spec fn read(x: m::Record) -> bool { match x { m::Record { flag } => flag } } fn main() {}";
    let file = "src/m.mkt";
    let public = "pub struct Record { pub flag: bool }";
    let hidden = "pub struct Record { flag: bool }";
    let check = |main: &str, record: &str| lower_02(&[("src/main.mkt", main), (file, record)]);
    check(source, public).unwrap();
    for (main, item, code) in [
        (source.into(), hidden, codes::PRIVATE_FIELD),
        (source.replace("Record { flag }", "Record(flag)"), hidden, codes::PATTERN_TYPE_MISMATCH),
        ("mod m; spec fn bad() -> m::Record { m::Record(false) } fn main() {}".into(), hidden, codes::WRONG_KIND),
    ] {
        let d = check(&main, item).unwrap_err();
        assert!(d.iter().any(|diag| diag.code == code), "{d:?}");
    }
}

#[test]
fn specification_updates_cannot_discard_an_alloc_error_base() {
    err02(
        "spec fn bad() -> AllocError { AllocError { ..false } } fn main() {}",
        makoto_syntax::codes::UNEXPECTED_TOKEN,
    );
}

#[test]
fn nested_spec_patterns_dispatch_in_source_order_and_keep_whole_bindings() {
    let source = "
spec fn classify(r: Result<Option<(u8, bool)>, u8>) -> int {
    match r {
        Ok(Some((0..=9, true))) => 100,
        Ok(Some((9 | 20, _))) => 200,
        Ok(Some((x, false))) => x as int,
        Ok(Some(pair)) => pair.0 as int + 1,
        Ok(None) => 400,
        Err(n) => n as int + 500,
    }
}
fn main() {
    assert classify(Ok(Some((9, true)))) == 100;
    assert classify(Ok(Some((9, false)))) == 200;
    assert classify(Ok(Some((20, true)))) == 200;
    assert classify(Ok(Some((10, false)))) == 10;
    assert classify(Ok(Some((255, true)))) == 256;
    assert classify(Ok(None)) == 400;
    assert classify(Err(1)) == 501;
}";
    for (src, valid) in [(source.to_string(), true), (source.replace("== 100", "== 200"), false)] {
        let (p, _) = ok02(&src);
        let interp = makoto_interp::Interpreter::new(&p).unwrap();
        let entry = interp.run_entry(&mut Vec::new()).unwrap();
        assert_eq!(entry.run.contracts_ok(), valid, "{:?}", entry.run);
    }
    err02(&source.replace("Ok(None) => 400,", ""), codes::NON_EXHAUSTIVE_PATTERNS);
    err02(&source.replace("Ok(None) => 400,", "Ok(None) => 400, Ok(Some(_)) => 500,"), codes::UNREACHABLE_PATTERN);
    err02(&source.replace("Err(n) => n as int + 500", "Err(n) => pair.0 as int"), codes::UNKNOWN_NAME);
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

#[test]
fn services_effects_and_partial_functions() {
    let src = r#"
partial fn spin(x: u64) -> u64 {
    if x == 0 { return 0; }
    while false { }
    loop { break; }
    spin(x - 1)
}
partial fn main() uses thread, env, rand, time, net, fs, alloc, io {
   let x = spin(1);
   let t = os_unix_ms();
   let s = os_steady_ms();
   print_bytes(b"ok");
}"#;
    let out = check_linked_package_as(LanguageProfile::V0_2, &[("src/main.mkt", src.as_bytes())], &Options::default(), &[])
        .unwrap_or_else(|d| panic!("{d:?}"));
    assert_eq!(out.effects.used, Effect::ALL);
    assert_eq!(out.effects.per_fn[1].charged, [Effect::Io, Effect::Time]);
    assert_eq!(check_capabilities(&out, &BTreeSet::new()).iter().count(), 8);
    let p = &out.program;
    assert!(p.func(p.entry.unwrap()).partial);
    let names: Vec<_> = p.fns.iter().skip(env::FIRST_USER_FN as usize + 2).map(|f| f.name.name.as_str()).collect();
    assert_eq!(names, ["os_steady_ms", "os_unix_ms", "print_bytes"]);
    let f = &p.fns[p.fns.len() - 2];
    assert_eq!(f.effects, [Effect::Time]);
    assert_eq!(f.ensures[0].origin, ClauseOrigin::Intrinsic);
    assert!(f.ensures[0].prop.span.is_dummy());
    err02("partial fn wait() { loop { break; } } fn main() { wait(); }", codes::PARTIAL_CALL_IN_TOTAL);
    err02("fn main() uses io { let t = os_unix_seconds(); }", codes::EFFECT_NOT_DECLARED);
    err02("fn main() uses io { let t = os_close(1); }", codes::EFFECT_NOT_DECLARED);
    err02("fn main() uses io { let t = os_net_close(1); }", codes::EFFECT_NOT_DECLARED);
    err02("fn f(x: Atomic<bool>) {} fn main() {}", codes::NON_INTEGER_ATOMIC);
}

#[test]
fn scratch_charges_allocation_to_the_caller() {
    let src = "fn visit(buf: &mut [u8]) {}
        fn work() uses alloc { visit(&mut scratch_bytes(4)); }
        fn main() uses alloc { work(); }";
    let out = check_linked_package_as(LanguageProfile::V0_2, &[("src/main.mkt", src.as_bytes())], &Options::default(), &[])
        .unwrap_or_else(|d| panic!("{d:?}"));
    assert!(out.effects.per_fn[0].charged.is_empty());
    assert_eq!(out.effects.per_fn[1].charged, [Effect::Alloc]);
    assert_eq!(out.effects.per_fn[2].charged, [Effect::Alloc]);
    assert_eq!(out.effects.used, [Effect::Alloc]);
    assert_eq!(out.effects.reachable, [Effect::Alloc]);
    assert!(check_capabilities(&out, &BTreeSet::from([Effect::Alloc])).is_empty());
    let denied = check_capabilities(&out, &BTreeSet::from([Effect::Io]));
    assert_eq!(denied.iter().filter(|d| d.code == codes::CAPABILITY_DENIED && d.message.contains("`alloc`")).count(), 2);

    for effects in ["", "uses io"] {
        err02(&src.replace("uses alloc", effects), codes::EFFECT_NOT_DECLARED);
    }
    err02(&src.replace("main() uses alloc", "main() uses io"), codes::EFFECT_NOT_DECLARED);
    err02(&src.replace("work();", "work(); println();"), codes::EFFECT_NOT_DECLARED);
    err02(&src.replace("scratch_bytes(4)", "scratch_bytes(0)"), codes::BAD_ARGUMENTS);
    err02("fn main() uses alloc, fs { let n = os_read(1, &mut scratch_bytes(8), 0, 8); }", codes::BAD_ARGUMENTS);
}

/// D-207: the driver links one `std` for the whole source graph, so a package can link a `std`
/// module that only a sibling dependency imports. Its functions are charged to the package
/// only when the package's own functions reach them; an ordinary dependency is charged in full.
#[test]
fn only_reached_functions_of_the_carried_std_are_charged() {
    const TEXT: &str = "pub fn quiet(n: u8) -> u8 { n }
        pub fn wide(n: u8) -> u8 uses alloc { n }
        pub fn relay(n: u8) -> u8 uses alloc { wide(n) }";
    const HEAVY: &str = "pub fn heavy(n: u8) -> u8 uses alloc { n }";
    let check = |main: &str, granted: &[Effect], carried: &[&str], dep: bool| {
        let mut files = vec![("src/main.mkt", main.as_bytes()), ("src/text.mkt", TEXT.as_bytes())];
        let mut linked = vec!["text".to_owned()];
        if dep {
            files.push(("src/heavy.mkt", HEAVY.as_bytes()));
            linked.push("heavy".to_owned());
        }
        let options = Options { package: "app".into(), granted: Some(granted.iter().copied().collect()) };
        let std_modules = BTreeSet::from(["text".to_owned()]);
        let carried = carried.iter().map(|m| m.to_string()).collect();
        check_linked_package_with_carried_std(LanguageProfile::V0_2, &files, &options, &linked, &std_modules, &BTreeSet::new(), &carried)
    };
    let names = |out: &FrontOutput| {
        let mut v: Vec<String> = out.effects.per_fn.iter().map(|f| f.name.to_string()).collect();
        v.sort();
        v
    };
    let denied = |d: &Diagnostics| {
        let mut v: Vec<String> = d.iter().filter(|d| d.code == codes::CAPABILITY_DENIED).map(|d| d.message.clone()).collect();
        v.sort();
        v
    };

    // Unreached: nothing of `text` is charged beyond `quiet`.
    let quiet = "use std::text; fn main() -> u8 { text::quiet(0) }";
    let out = check(quiet, &[], &["text"], false).unwrap_or_else(|d| panic!("{d:?}"));
    assert_eq!(names(&out), ["main::main", "text::quiet"]);
    assert!(out.effects.used.is_empty() && out.effects.reachable.is_empty());
    // Before D-207, and still for `std` itself (an empty carried set), every function counts.
    let all = check(quiet, &[], &[], false).unwrap_err();
    let refused = denied(&all);
    assert_eq!(refused.len(), 2, "{refused:?}");
    assert!(refused[0].contains("`text::relay` uses `alloc`") && refused[1].contains("`text::wide` uses `alloc`"), "{refused:?}");
    let out = check(quiet, &[Effect::Alloc], &[], false).unwrap_or_else(|d| panic!("{d:?}"));
    assert_eq!(out.effects.used, [Effect::Alloc]);
    assert_eq!(names(&out).len(), 4);

    // Reached through another carried function: charged, and the caller must declare it.
    let relay = "use std::text; fn main() -> u8 uses alloc { text::relay(0) }";
    let refused = denied(&check(relay, &[], &["text"], false).unwrap_err());
    assert_eq!(refused.len(), 3, "{refused:?}");
    assert!(refused.iter().any(|m| m.contains("`main::main`")) && refused.iter().any(|m| m.contains("`text::wide`")));
    let out = check(relay, &[Effect::Alloc], &["text"], false).unwrap_or_else(|d| panic!("{d:?}"));
    assert_eq!(names(&out), ["main::main", "text::relay", "text::wide"]);
    assert_eq!(out.effects.used, [Effect::Alloc]);
    assert_eq!(out.effects.reachable, [Effect::Alloc]);

    // An ordinary dependency is charged in full (ch. 01 §5.2), reached or not.
    let refused = denied(&check(quiet, &[], &["text"], true).unwrap_err());
    assert_eq!(refused.len(), 1, "{refused:?}");
    assert!(refused[0].contains("`heavy::heavy` uses `alloc`"), "{refused:?}");
}

#[test]
fn services_vector_contracts() {
    let src = "fn empty() -> Vec<u8> { vec_new() } fn main() {}";
    let (p, _) = ok02(src);
    let f = p.fns.last().unwrap();
    assert_eq!(f.name.name, "vec_new<u8>");
    assert_eq!(f.ensures.len(), 2);
    assert!(f.ensures.iter().all(|c| c.origin == ClauseOrigin::Intrinsic));
    err02("fn main() { let mut v: Vec<u8> = vec_new(); let ok = vec_try_reserve(&mut v, 1); }", codes::EFFECT_NOT_DECLARED);
}

#[test]
fn services_drops_are_path_sensitive() {
    let src = "fn sink(v: Vec<u8>) -> usize { v.len() }
        fn choose(x: bool) -> usize uses alloc {
            let mut v: Vec<u8> = vec_new();
            let ok = vec_try_reserve(&mut v, 4);
            if ok { vec_push(&mut v, 1); }
            if x { sink(v) } else { 0 }
        }
        fn main() uses alloc { let a = choose(true); let b = choose(false); }";
    let out = check_linked_package_as(LanguageProfile::V0_2, &[("src/main.mkt", src.as_bytes())], &Options::default(), &[])
        .unwrap_or_else(|d| panic!("{d:?}"));
    let kinds = stmts(&out.program);
    assert_eq!(kinds.iter().filter(|s| matches!(s, StmtKind::Drop { .. })).count(), 2);
    let (p, _) = ok02("fn main() { let mut v: Vec<u8> = vec_new(); v = vec_new(); }");
    assert_eq!(stmts(&p).iter().filter(|s| matches!(s, StmtKind::Drop { .. })).count(), 2);
    ok02("fn main() { let v: Vec<u8> = vec_new(); loop decreases 0 { let w: Vec<u8> = vec_new(); break; } }");
    ok02("fn f(x: Result<u64,u8>) -> Result<u64,u8> { let v: Vec<u8> = vec_new(); let y = x?; Ok(y) } fn main() {}");
    ok02("fn f(x: Token) -> Token { x } #[linear] struct Token { n: u64 } fn main() {}");
    err02("#[linear] struct Token { n: u64 } fn f(x: Token) {} fn main() {}", codes::LINEAR_NOT_CONSUMED);
    err02("#[linear] struct Token { n: u64 } fn f(v: Vec<Token>) {} fn main() {}", codes::LINEAR_ELEMENT);
    err02("#[linear] struct T { n: u64 } fn f(x: T, r: Result<u64,u8>) -> Result<T,u8> { let y = r?; Ok(x) } fn main() {}", codes::LINEAR_NOT_CONSUMED);
    err02("#[linear] struct T { n: u64 } fn main() { loop decreases 0 { let x = T { n: 0 }; break; } }", codes::LINEAR_NOT_CONSUMED);
}

#[test]
fn services_deref_moves_owners_and_preserves_loan_modes() {
    let (p, _) = ok02("fn take(b: Box<u8>) -> u8 { *b }
                         fn get(s: &Shared<u8>) -> u8 { *s }
                         fn set(b: &mut Box<u8>) { *b = 1; } fn main() {}");
    assert!(stmts(&p).iter().any(|s| matches!(s, StmtKind::Let { rv: Rvalue::Unbox(Operand::Move(_)), .. })));
    err02("fn f(b: Box<u8>) { let x = *b; let y = *b; } fn main() {}", codes::USE_AFTER_MOVE);
    err02("fn f(s: &mut Shared<u8>) { *s = 1; } fn main() {}", codes::WRITE_THROUGH_SHARED);
    err02("fn bump(n: &mut u8) { n = 1; } fn main() uses alloc { match shared_try_new(5u8) {
        Some(s) => { bump(&mut *s); } None => {} } }", codes::WRITE_THROUGH_SHARED);
    err02("fn f(b: &Box<Vec<u8>>) { let x = *b; } fn main() {}", codes::MOVE_OUT_OF_BORROW);
}

#[test]
fn services_embedded_windows() {
    let src = r#"fn main() uses env, rand, net {
        let mut out: [u8; 16] = [0u8; 16];
        let a = os_arg(0, &mut out);
        let b = os_env_get(b"NAME", &mut out);
        let c = os_random(&mut out, 8);
        let d = os_recv(1, &mut out, 4, 8, 0);
        let e = os_connect(b"localhost", 9, 80, 100);
    }"#;
    let (p, _) = ok02(src);
    let hosts: Vec<_> = p.fns.iter().filter(|f| matches!(f.intrinsic, Some(Intrinsic::Host(_)))).collect();
    assert_eq!(hosts.len(), 5);
    for f in hosts {
        let Some(Intrinsic::Host(op)) = f.intrinsic else { unreachable!() };
        assert_eq!(f.effects, [op.effect().unwrap()]);
        assert!(f.requires.is_empty());
        assert!(f.ensures.iter().all(|c| c.origin == ClauseOrigin::Intrinsic && c.prop.span.is_dummy()));
        if op == HostOp::Connect {
            assert_eq!(f.ensures.len(), 1);
        } else {
            assert_eq!(f.ensures.len(), 2);
            assert!(matches!(f.ensures[1].prop.kind, SpecKind::If(..)));
        }
    }
}

#[test]
fn services_scoped_owners() {
    let (p, _) = ok02("fn main() {
        let a = { let v: Vec<u8> = vec_new(); v.len() };
        let b: Vec<u8> = { let w: Vec<u8> = vec_new(); w };
        let c = b.len();
    }");
    let f = p.func(p.entry.unwrap());
    let body = f.body.as_ref().unwrap();
    let local = |name: &str| LocalId(f.locals.iter().position(|l| matches!(&l.origin,
        LocalOrigin::Source { name: n, .. } if n == name)).unwrap() as u32);
    let drop_at = |id: LocalId| body.iter().position(|s| matches!(&s.kind, StmtKind::Drop { place } if place.local == id));
    let init_at = |id: LocalId| body.iter().position(|s| matches!(&s.kind, StmtKind::Let { dst, .. } if *dst == id)).unwrap();
    assert!(drop_at(local("v")).unwrap() < init_at(local("a")));
    assert_eq!(drop_at(local("w")), None);
    assert!(drop_at(local("b")).unwrap() > init_at(local("c")));
    err02("fn main() { let v: Vec<u8> = vec_new(); v; let n = v.len(); }", codes::USE_AFTER_MOVE);
    err02("#[linear] struct T { n: u8 } partial fn main() { { let t = T { n: 1 }; } loop {} }", codes::LINEAR_NOT_CONSUMED);
    err02("fn f(t: Task<u8>) uses alloc { let b = box_try_new(t); } fn main() {}", codes::LINEAR_ELEMENT);
}

#[test]
fn services_network_contracts() {
    let (p, _) = ok02(r#"fn main() uses net {
        let l = os_listen(b"127.0.0.1", 9, 0, 1);
        let port = os_local_port(l);
        let h = os_accept(l, 2);
        let n = os_send(h, b"ok", 0, 2, 3);
        let s = os_shutdown(h, 2);
        let z = os_net_close(h);
    }"#);
    let hosts: Vec<_> = p.fns.iter().filter(|f| matches!(f.intrinsic, Some(Intrinsic::Host(_)))).collect();
    assert_eq!(hosts.len(), 6);
    assert!(hosts.iter().all(|f| f.effects == [Effect::Net] && f.ensures.len() == 1 && f.requires.is_empty()));
}

#[test]
fn services_checked_string_loans() {
    let src = r#"const WORD: str = "水";
        fn rd(s: &str) -> usize { s.len() }
        fn forward(s: &str) -> usize { rd(&s) }
        fn main() -> u8 {
            let n = forward(WORD);
            let m = rd("水");
            if n == 3 && m == n { 0 } else { 1 }
        }"#;
    let (p, _) = ok02(src);
    let i = makoto_interp::Interpreter::new(&p).unwrap();
    assert_eq!(i.run_entry(&mut Vec::new()).unwrap().exit_status, Some(0));
    err02(r#"const T: str = "\xff"; fn main() {}"#, codes::NOT_CONSTANT);
    err02(r#"fn rd(s: &str) {} fn main() { rd(b"\xc0\xaf"); }"#, codes::LOAN_TYPE);
    err02("fn rd(s: &mut str) {} fn main() {}", codes::BAD_TYPE_POSITION);
    err02("fn rd(s: &str) {} fn f(s: &str) { rd(&s[1..2]); } fn main() {}", codes::LOAN_TYPE);
    ok02(r#"fn rd(b: &[u8]) {} fn main() { rd(b"\xff"); }"#);
}

#[test]
fn services_vec_try_push_and_oom() {
    use makoto_interp::{AllocFailure, Interpreter};
    let src = "fn main() -> u8 uses alloc {
        let mut v: Vec<u8> = vec_new();
        let pushed: Result<(), AllocError> = v.try_push(7);
        match pushed {
            Ok(_) => { assert v.len() == 1; v[0] }
            Err(_) => { assert v.len() == 0; 42 }
        }
    }";
    let (p, _) = ok02(src);
    for (failure, expected) in [(AllocFailure::Never, 7), (AllocFailure::At(0), 42)] {
        let i = Interpreter::new(&p).unwrap().with_alloc_failure(failure);
        let run = i.run_entry(&mut Vec::new()).unwrap();
        assert_eq!(run.exit_status, Some(expected));
        assert!(run.run.contracts_ok() && run.run.unknown.is_empty());
        assert_eq!(run.run.allocations, 1);
    }
    ok02("fn main() uses alloc { let mut v: Vec<u8> = vec_new(); let r = v.try_reserve(2);
          match r { Ok(_) => { v.push_within_capacity(1); } Err(_) => {} } }");
    err02("fn main() { let mut v: Vec<u8> = vec_new(); let r = v.try_push(2); }", codes::EFFECT_NOT_DECLARED);
    err02("fn main() uses alloc { let mut v: Vec<u8> = vec_new(); let r = v.try_push(true); }", codes::TYPE_MISMATCH);
}

#[test]
fn services_amount_regression() {
    let p = lower_02(&[
        ("src/main.mkt", include_str!("../../../examples/0.2/amount/src/main.mkt")),
        ("src/amount.mkt", include_str!("../../../examples/0.2/amount/src/amount.mkt")),
        ("src/amount.spec.mkt", include_str!("../../../examples/0.2/amount/src/amount.spec.mkt")),
        ("src/amount.proof.mkt", include_str!("../../../examples/0.2/amount/src/amount.proof.mkt")),
    ]).unwrap();
    let i = makoto_interp::Interpreter::new(&p).unwrap();
    let tests = i.run_tests(&mut Vec::new()).unwrap();
    assert_eq!(tests.tests.len(), 2);
    assert!(tests.tests.iter().all(|t| t.passed() && t.run.unknown.is_empty()));
    let examples = i.run_examples(&mut Vec::new()).unwrap();
    assert_eq!(examples.examples.len(), 16);
    assert!(examples.examples.iter().all(|e| e.passed()));
    let run = i.run_entry(&mut Vec::new()).unwrap();
    assert_eq!(run.exit_status, Some(0));
    assert!(run.run.contracts_ok() && run.run.unknown.is_empty());
    assert_eq!(run.run.output, b"12.50\n0.05\n3402823669209384634633746074317682114.55\nerror 2\nerror 4\n");
}

#[test]
fn services_closed_vec_literals_require_the_element_type() {
    let root = "mod packet; fn main() {}";
    let implementation = "pub fn count(input: &Vec<u8>) -> usize { input.len() }";
    let spec = "pub fn count(input: &Vec<u8>) -> usize ensures result == input.len();
                example count([]) == 0;
                example count([1, 2]) != 1;";
    let check = |spec: &str| lower_02(&[
        ("src/main.mkt", root),
        ("src/packet.mkt", implementation),
        ("src/packet.spec.mkt", spec),
    ]);
    let mut p = check(spec).unwrap();
    let i = makoto_interp::Interpreter::new(&p).unwrap();
    let report = i.run_examples(&mut Vec::new()).unwrap();
    assert_eq!(report.examples.len(), 2);
    assert!(report.examples.iter().all(|e| e.passed()));
    let bad = check(&spec.replace("[1, 2]", "[1, true]")).unwrap_err();
    assert!(bad.iter().any(|e| e.code == codes::TYPE_MISMATCH));
    let SpecKind::SeqLit(values) = &mut p.examples[1].args[0].before.kind else { panic!() };
    values[0].ty = Ty::Bool;
    values[0].kind = SpecKind::Bool(true);
    assert!(makoto_validate::validate(&p).is_err());
}

#[test]
fn services_string_owner_preserves_multibyte_data_on_oom() {
    use makoto_interp::{AllocFailure, Interpreter};
    let main = r#"mod string;
use string::String;
use string::bytes;
fn main() -> u8 uses alloc {
    match String::try_from("水") {
        Ok(s) => {
            let mut owned = s;
            let appended = owned.try_push_str("!");
            match appended {
                Ok(_) => {
                    assert bytes(owned) == [230u8, 176u8, 180u8, 33u8];
                    if owned.byte_len() == 4 { 0 } else { 1 }
                }
                Err(_) => {
                    assert bytes(owned) == [230u8, 176u8, 180u8];
                    if owned.byte_len() == 3 { 2 } else { 3 }
                }
            }
        }
        Err(_) => 4,
    }
}"#;
    let p = lower_02(&[
        ("src/main.mkt", main),
        ("src/string.mkt", include_str!("../../../std/text/src/string.mkt")),
        ("src/string.proof.mkt", include_str!("../../../std/text/src/string.proof.mkt")),
        ("src/string.spec.mkt", include_str!("../../../std/text/src/string.spec.mkt")),
    ]).unwrap();
    for (failure, expected) in [(AllocFailure::Never, 0), (AllocFailure::At(0), 4), (AllocFailure::At(1), 2)] {
        let i = Interpreter::new(&p).unwrap().with_alloc_failure(failure);
        let run = i.run_entry(&mut Vec::new()).unwrap();
        assert_eq!(run.exit_status, Some(expected));
        assert!(run.run.contracts_ok() && run.run.unknown.is_empty(), "{run:?}");
    }
}

#[test]
fn services_router_regression() {
    let p = lower_02(&[
        ("src/main.mkt", include_str!("../../../examples/0.2/router/src/main.mkt")),
        ("src/router.mkt", include_str!("../../../examples/0.2/router/src/router.mkt")),
        ("src/router.spec.mkt", include_str!("../../../examples/0.2/router/src/router.spec.mkt")),
    ]).unwrap();
    let i = makoto_interp::Interpreter::new(&p).unwrap();
    let tests = i.run_tests(&mut Vec::new()).unwrap();
    assert_eq!(tests.tests.len(), 2);
    assert!(tests.tests.iter().all(|t| t.passed() && t.run.unknown.is_empty()));
    let examples = i.run_examples(&mut Vec::new()).unwrap();
    assert_eq!(examples.examples.len(), 4);
    assert!(examples.examples.iter().all(|e| e.passed()));
    let run = i.run_entry(&mut Vec::new()).unwrap();
    assert_eq!(run.exit_status, Some(0));
    assert!(run.run.contracts_ok() && run.run.unknown.is_empty());
    assert_eq!(run.run.output, b"200 2\n418 12\n404 0\n404 0\n");
}

#[test]
fn services_fallible_owner_contracts() {
    use makoto_interp::{candidate::evaluate, AllocFailure, Interpreter, SpecValue};
    use std::sync::Arc;
    let (p, _) = ok02("fn main() -> u8 uses alloc {
        let b = box_try_new(17u8);
        let x: u8 = match b { Some(item) => *item, None => 0 };
        let y: u8 = match shared_try_new(23u8) {
            Some(item) => { let copy = shared_clone(&item); *copy }
            None => 0,
        };
        assert x == 0 || x == 17;
        assert y == 0 || y == 23;
        x +% y
    }");
    let record = |op| p.fns.iter().find(|f| f.intrinsic == Some(Intrinsic::Heap(op))).unwrap();
    for op in [HeapOp::BoxTryNew, HeapOp::SharedTryNew] {
        let f = record(op);
        assert!(f.requires.is_empty());
        assert_eq!(f.ensures.len(), 1);
        assert_eq!(f.ensures[0].origin, ClauseOrigin::Intrinsic);
        assert_eq!(f.effects, [Effect::Alloc]);
        let SpecKind::Match(scrut, arms) = &f.ensures[0].prop.kind else { panic!() };
        assert!(matches!(scrut.kind, SpecKind::Result));
        assert_eq!(arms.len(), 2);
        let SpecPattern::Some(Some(b)) = &arms[0].pattern else { panic!() };
        let SpecKind::Binary(SpecBinOp::Eq, lhs, rhs) = &arms[0].body.kind else { panic!() };
        assert_eq!(lhs.ty, b.ty);
        assert_eq!(lhs.kind, SpecKind::Bound(b.id));
        assert_eq!(rhs.kind, SpecKind::Local(LocalId(0)));
        assert_eq!(rhs.ty, Ty::Int(IntTy::U8));
        assert_eq!(arms[1].pattern, SpecPattern::None);
        assert_eq!(arms[1].body.kind, SpecKind::Bool(true));

        let entry = [(LocalId(0), SpecValue::int(17))];
        for (value, valid) in [(Some(17), true), (Some(18), false), (None, true)] {
            let result = SpecValue::Option(value.map(|x| Arc::new(SpecValue::int(x))));
            let verdict = evaluate(&p, &f.ensures[0].prop, &entry, &[], Some(&result));
            assert_eq!(verdict, Some(SpecValue::Bool(valid)));
        }

        // A comparison between different types is limited to that exact
        // constructor's payload equality, never inequality or another type.
        for change_op in [false, true] {
            let mut bad = p.clone();
            let f = bad.fns.iter_mut().find(|g| g.intrinsic == Some(Intrinsic::Heap(op))).unwrap();
            let SpecKind::Match(_, arms) = &mut f.ensures[0].prop.kind else { panic!() };
            let SpecKind::Binary(bin, _, rhs) = &mut arms[0].body.kind else { panic!() };
            if change_op {
                *bin = SpecBinOp::Ne;
            } else {
                **rhs = Spec::new(SpecKind::Int("17".into()), Ty::Int(IntTy::U64), rhs.span);
            }
            let ds = makoto_validate::validate(&bad).unwrap_err();
            assert!(ds.iter().any(|d| d.code == "E0903"), "{ds:?}");
        }
    }
    // Copying this clause onto an ordinary function of the same signature
    // must not grant it the embedded constructor's special comparison rule.
    let (mut bad, _) = ok02("fn wrap(x: u8) -> Option<Box<u8>> uses alloc { box_try_new(x) } fn main() {}");
    let mut clause = record(HeapOp::BoxTryNew).ensures[0].clone();
    clause.origin = ClauseOrigin::Inline;
    bad.fns.iter_mut().find(|f| f.name.name == "wrap").unwrap().ensures.push(clause);
    let ds = makoto_validate::validate(&bad).unwrap_err();
    assert!(ds.iter().any(|d| d.code == "E0903"), "{ds:?}");

    let clone = record(HeapOp::SharedClone);
    assert!(clone.requires.is_empty() && clone.effects.is_empty());
    assert_eq!(clone.ensures.len(), 1);
    let SpecKind::Binary(SpecBinOp::Eq, lhs, rhs) = &clone.ensures[0].prop.kind else { panic!() };
    assert_eq!(lhs.kind, SpecKind::Result);
    assert_eq!(rhs.kind, SpecKind::Local(LocalId(0)));
    for (value, valid) in [(23, true), (24, false)] {
        let entry = [(LocalId(0), SpecValue::int(23))];
        let verdict = evaluate(&p, &clone.ensures[0].prop, &entry, &[], Some(&SpecValue::int(value)));
        assert_eq!(verdict, Some(SpecValue::Bool(valid)));
    }
    for (failure, expected) in [(AllocFailure::Never, 40), (AllocFailure::At(0), 23), (AllocFailure::At(1), 17)] {
        let i = Interpreter::new(&p).unwrap().with_alloc_failure(failure);
        let run = i.run_entry(&mut Vec::new()).unwrap();
        assert_eq!(run.exit_status, Some(expected));
        assert!(run.run.contracts_ok() && run.run.unknown.is_empty());
        assert_eq!(run.run.allocations, 2);
    }
    err02("fn f(s: &Shared<u8>) { assert s == 1u8; } fn main() {}", codes::BAD_OPERANDS);
}

#[test]
fn services_shared_handles_stay_opaque() {
    use makoto_interp::{AllocFailure, Interpreter};
    let (p, _) = ok02("fn main() -> u8 uses alloc, thread {
        let m = mutex_new(17u8);
        let owner = shared_try_new(m);
        let a = atomic_new(23u8);
        let second = shared_try_new(a);
        match owner { Some(x) => { let t = shared_clone(&x); } None => {} }
        match second { Some(y) => { let t = shared_clone(&y); } None => {} }
        0
    }");
    for failure in [AllocFailure::Never, AllocFailure::At(0), AllocFailure::At(1)] {
        let i = Interpreter::new(&p).unwrap().with_alloc_failure(failure);
        let run = i.run_entry(&mut Vec::new()).unwrap();
        assert_eq!(run.exit_status, Some(0));
        assert!(run.run.contracts_ok() && run.run.unknown.is_empty());
        assert_eq!(run.run.allocations, 2);
    }
    for ty in ["Mutex<u8>", "Atomic<u8>", "Task<u8>", "Shared<Mutex<u8>>", "Option<Box<Atomic<u8>>>"] {
        err02(&format!("fn f(s: &{ty}) {{ assert s != s; }} fn main() {{}}"), codes::BAD_OPERANDS);
    }
    let (mut bad, _) = ok02("struct S { a: Atomic<u8>, tag: u8 } fn f(s: &S) requires s.tag == s.tag {} fn main() {}");
    let f = bad.fns.iter_mut().find(|f| f.name.name == "f").unwrap();
    let SpecKind::Binary(_, lhs, rhs) = &mut f.requires[0].prop.kind else { panic!() };
    for side in [lhs, rhs] {
        let SpecKind::Field(obj, _) = &side.kind else { panic!() };
        *side = obj.clone();
    }
    let ds = makoto_validate::validate(&bad).unwrap_err();
    assert!(ds.iter().any(|d| d.code == "E0903"), "{ds:?}");
    err02("struct S { a: Atomic<u8> } fn f(s: &S) { assert s == s; } fn main() {}", codes::BAD_OPERANDS);
}
