//! Negative tests: for every static rule, a minimal program that violates it and the expected
//! diagnostic code (`makoto_front::codes`).

mod common;

use common::*;
use makoto_front::codes::*;

const MAIN: &str = "fn main() {}\n";

fn with_main(body: &str) -> String {
    format!("{body}\nfn main() {{}}\n")
}

// ---------------------------------------------------------------------------------------------
// Package and module structure

#[test]
fn module_structure() {
    rejects_files(&[("src/main.mkt", MAIN), ("lib/x.mkt", "")], MISPLACED_SOURCE);
    rejects_files(&[("src/main.mkt", MAIN), ("src/a/b.mkt", "")], MISPLACED_SOURCE);
    rejects_files(&[("src/main.mkt", MAIN), ("src/main.mkt", MAIN)], DUPLICATE_FILE);
    rejects_files(&[("src/x.mkt", MAIN)], NO_ROOT_MODULE);
    rejects_files(&[("src/main.mkt", "mod fn;\nfn main() {}"), ("src/fn.mkt", "")], BAD_MODULE_NAME);
    rejects_files(&[("src/main.mkt", "mod a;\nfn main() {}"), ("src/a.mkt", "mod b;"), ("src/b.mkt", "")], MOD_OUTSIDE_ROOT);
    rejects_files(&[("src/main.mkt", "mod a;\nfn main() {}")], MISSING_MODULE_FILE);
    rejects_files(&[("src/main.mkt", MAIN), ("src/a.mkt", "")], ORPHAN_FILE);
    rejects_files(&[("src/main.mkt", MAIN), ("src/main2.spec.mkt", "")], ORPHAN_FILE);
    rejects_files(&[("src/main.mkt", "mod a;\nmod a;\nfn main() {}"), ("src/a.mkt", "")], DUPLICATE_MODULE);
    rejects_files(&[("src/main.mkt", "mod main;\nfn main() {}")], DUPLICATE_MODULE);
    rejects_files(&[("src/main.mkt", MAIN), ("src/lib.mkt", "")], UNSUPPORTED_LIBRARY);
    // Other files (manifest, proof scripts) are not sources.
    ok_files(&[("src/main.mkt", MAIN), ("Kamotsu.toml", "[package]"), ("proofs/x.lean", "x")]);
}

#[test]
fn module_cycle() {
    rejects_files(
        &[
            ("src/main.mkt", "mod a;\nmod b;\nfn main() {}"),
            ("src/a.mkt", "use b::g;\npub fn f() { g(); }"),
            ("src/b.mkt", "pub fn g() {}\npub fn h() { a::f(); }"),
            ("src/a.spec.mkt", ""),
        ],
        MODULE_CYCLE,
    );
}

#[test]
fn parse_errors_stop_before_resolution() {
    let codes = err_codes_files(&[("src/main.mkt", "fn main() { let x = ; }")]);
    assert!(codes.iter().all(|c| c.as_str() < "E0300"), "{codes:?}");
}

// ---------------------------------------------------------------------------------------------
// Names, imports, visibility

#[test]
fn names() {
    rejects("fn main() { let x = y; }", UNKNOWN_NAME);
    rejects("fn main() { g(); }", UNKNOWN_NAME);
    rejects(&with_main("fn f() {}\nfn f() {}"), DUPLICATE_DEFINITION);
    rejects(&with_main("fn f() {}\nconst f: u8 = 1;"), DUPLICATE_DEFINITION);
    rejects(&with_main("fn print_int(x: i64) {}"), DUPLICATE_DEFINITION);
    rejects_files(&[("src/main.mkt", "mod a;\nuse a::f;\nfn f() {}\nfn main() {}"), ("src/a.mkt", "pub fn f() {}")], DUPLICATE_DEFINITION);
    rejects_files(&[("src/main.mkt", "mod a;\nfn main() { a::f(); }"), ("src/a.mkt", "fn f() {}")], PRIVATE_ITEM);
    rejects_files(&[("src/main.mkt", "mod a;\nuse a::f;\nfn main() {}"), ("src/a.mkt", "fn f() {}")], PRIVATE_ITEM);
    rejects_files(&[("src/main.mkt", "mod a;\nuse b::f;\nfn main() {}"), ("src/a.mkt", "")], BAD_IMPORT);
    rejects_files(&[("src/main.mkt", "mod a;\nuse a::g;\nfn main() {}"), ("src/a.mkt", "pub fn f() {}")], BAD_IMPORT);
    // No re-exports: an import is not an item of its module.
    rejects_files(
        &[("src/main.mkt", "mod a;\nmod b;\nuse b::f;\nfn main() {}"), ("src/a.mkt", "pub fn f() {}"), ("src/b.mkt", "use a::f;")],
        BAD_IMPORT,
    );
    rejects(&with_main("fn f() {}\nfn g() { let x = f; }"), WRONG_KIND);
    rejects(&with_main("fn f() -> u8 { 1 }\nfn g() { let x = f { a: 1 }; }"), WRONG_KIND);
    rejects(&with_main("enum E { A }\nfn g() { let x = E::B; }"), UNKNOWN_MEMBER);
    rejects(&with_main("struct S { a: u8 }\nfn g(s: S) -> u8 { s.b }"), UNKNOWN_MEMBER);
    rejects(&with_main("struct S { a: u8, a: u8 }"), DUPLICATE_MEMBER);
    rejects(&with_main("enum E { A, A }"), DUPLICATE_MEMBER);
    rejects(&with_main("fn f(a: u8, a: u8) {}"), DUPLICATE_MEMBER);
    rejects_files(
        &[("src/main.mkt", "mod a;\nuse a::a;\nfn main() { let x = a::A; }"), ("src/a.mkt", "pub enum a { A }")],
        AMBIGUOUS_PATH,
    );
}

#[test]
fn field_visibility() {
    let a = "pub struct S { pub x: u8, y: u8 }\npub fn make() -> S { S { x: 1, y: 2 } }";
    rejects_files(&[("src/main.mkt", "mod a;\nuse a::S;\nfn f(s: S) -> u8 { s.y }\nfn main() {}"), ("src/a.mkt", a)], PRIVATE_FIELD);
    rejects_files(&[("src/main.mkt", "mod a;\nuse a::S;\nfn f() -> S { S { x: 1, y: 2 } }\nfn main() {}"), ("src/a.mkt", a)], PRIVATE_FIELD);
    rejects_files(&[("src/main.mkt", "mod a;\nuse a::S;\nfn f(s: S) { let mut t = s; t.y = 3; }\nfn main() {}"), ("src/a.mkt", a)], PRIVATE_FIELD);
    ok_files(&[("src/main.mkt", "mod a;\nuse a::S;\nfn f(s: S) -> u8 { s.x }\nfn main() {}"), ("src/a.mkt", a)]);
}

#[test]
fn sealed_interface_references() {
    // A contract declaration may not mention a type defined in the implementation file.
    rejects_files(
        &[
            ("src/main.mkt", "mod a;\nfn main() {}"),
            ("src/a.spec.mkt", "pub fn f(x: T) -> u8;"),
            ("src/a.mkt", "pub type T = u8;\npub fn f(x: T) -> u8 { x }"),
        ],
        SPEC_FILE_REFERENCE,
    );
    // Nor import a name that is not spec-visible.
    rejects_files(
        &[
            ("src/main.mkt", "mod a;\nmod b;\nfn main() {}"),
            ("src/a.spec.mkt", "use b::g;"),
            ("src/a.mkt", ""),
            ("src/b.mkt", "pub fn g() {}"),
        ],
        SPEC_FILE_REFERENCE,
    );
    // A spec function in a proof file is not spec-visible.
    rejects_files(
        &[
            ("src/main.mkt", "mod a;\nfn main() {}"),
            ("src/a.spec.mkt", "pub spec fn s(x: int) -> int { h(x) }"),
            ("src/a.mkt", ""),
            ("src/a.proof.mkt", "spec fn h(x: int) -> int { x }"),
        ],
        SPEC_FILE_REFERENCE,
    );
}

// ---------------------------------------------------------------------------------------------
// Contract declarations

#[test]
fn contract_declarations() {
    rejects_files(&[("src/main.mkt", "mod a;\nfn main() {}"), ("src/a.spec.mkt", "pub fn f(x: u8) -> u8;"), ("src/a.mkt", "")], DECL_WITHOUT_BODY);
    rejects_files(
        &[("src/main.mkt", "mod a;\nfn main() {}"), ("src/a.spec.mkt", "pub fn f(x: u8) -> u8;"), ("src/a.mkt", "pub fn f(y: u8) -> u8 { y }")],
        DECL_MISMATCH,
    );
    rejects_files(
        &[("src/main.mkt", "mod a;\nfn main() {}"), ("src/a.spec.mkt", "pub fn f(x: u8) -> u8;"), ("src/a.mkt", "pub fn f(x: u16) -> u8 { 1 }")],
        DECL_MISMATCH,
    );
    rejects_files(
        &[("src/main.mkt", "mod a;\nfn main() {}"), ("src/a.spec.mkt", "pub fn f(x: u8) -> u8;"), ("src/a.mkt", "fn f(x: u8) -> u8 { x }")],
        DECL_MISMATCH,
    );
    rejects_files(
        &[("src/main.mkt", "mod a;\nfn main() {}"), ("src/a.spec.mkt", "pub fn f(x: &u8) -> u8;"), ("src/a.mkt", "pub fn f(x: &mut u8) -> u8 { x }")],
        DECL_MISMATCH,
    );
    rejects_files(
        &[("src/main.mkt", "mod a;\nfn main() {}"), ("src/a.spec.mkt", "pub fn f(x: u8) -> u8;"), ("src/a.mkt", "pub fn f(x: u8) -> u16 { 1 }")],
        DECL_MISMATCH,
    );
    rejects_files(
        &[
            ("src/main.mkt", "mod a;\nfn main() {}"),
            ("src/a.spec.mkt", "pub fn f(x: u8) -> u8 ensures result == x;"),
            ("src/a.mkt", "pub fn f(x: u8) -> u8 requires x > 0 { x }"),
        ],
        IMPL_HAS_CLAUSES,
    );
}

// ---------------------------------------------------------------------------------------------
// Types

#[test]
fn types() {
    rejects(&with_main("fn g() {}\nfn f(x: g) {}"), NOT_A_TYPE);
    rejects("fn main() { let x: int = 5; }", BAD_TYPE_POSITION);
    rejects(&with_main("fn f(x: nat) {}"), BAD_TYPE_POSITION);
    rejects(&with_main("fn f() -> Seq<u8> { unreachable }"), BAD_TYPE_POSITION);
    rejects(&with_main("struct S { o: Option<u8> }"), BAD_TYPE_POSITION);
    rejects(&with_main("struct S { u: () }"), BAD_TYPE_POSITION);
    rejects(&with_main("struct T { a: u8 }\nstruct S { a: [T; 2] }"), BAD_TYPE_POSITION);
    rejects(&with_main("struct T { a: u8 }\nfn f(x: Option<T>) {}"), BAD_TYPE_POSITION);
    rejects(&with_main("struct T { a: u8 }\ntype R = T where true;"), BAD_TYPE_POSITION);
    rejects(&with_main("type R = int where self > 0;"), BAD_TYPE_POSITION);
    rejects(&with_main("type A = B;\ntype B = A;"), TYPE_CYCLE);
    rejects(&with_main("struct S { s: S }"), TYPE_CYCLE);
    rejects(&with_main("struct S { t: T }\nstruct T { s: S }"), TYPE_CYCLE);
    rejects(&with_main("const A: u8 = B;\nconst B: u8 = A;"), TYPE_CYCLE);
    rejects(&with_main("const N: usize = M;\nconst M: usize = N;\nstruct S { a: [u8; N] }"), TYPE_CYCLE);
    rejects(&with_main("type P = u8 where self < C;\nconst C: P = 5;"), TYPE_CYCLE);
    rejects(&with_main("struct S { a: [u8; 70000] }"), BAD_ARRAY_LENGTH);
    let big = vec!["0u8"; 65536].join(", ");
    rejects(&format!("fn main() {{ let a = [{big}]; }}"), BAD_ARRAY_LENGTH);
    rejects(&with_main("struct S { a: [u8; 0 - 1] }"), CONST_DOMAIN);
    rejects(&with_main("struct T { a: u8 }\n#[derive(Copy)]\nstruct S { t: T }"), BAD_DERIVE_COPY);
    rejects(&with_main("type P = u8 where forall |i: int| i < self;"), BAD_REFINEMENT);
    rejects(&with_main("spec fn s(x: u8) -> bool { true }\ntype P = u8 where s(self);"), BAD_REFINEMENT);
    rejects(&with_main("type P = u8 where self + 1;"), TYPE_MISMATCH);
}

#[test]
fn mutable_referents_cannot_refine_a_slice_or_array() {
    for (base, code, reason) in [
        ("[u8]", makoto_syntax::codes::MISPLACED_REFERENCE_TYPE, "a slice type is only allowed behind a reference"),
        ("[u8; 2]", BAD_TYPE_POSITION, "the base of a refinement must be a scalar"),
    ] {
        let src = with_main(&format!("type R = {base} where true; pub fn touch(xs: &mut R) {{}}"));
        let errors = check_main(&src).err().expect("aggregate refinement base must be rejected");
        assert!(errors.iter().any(|d| d.code == code && d.message.contains(reason)),
            "{}", render(&[("src/main.mkt", &src)], &errors));
    }
}

// ---------------------------------------------------------------------------------------------
// Constants

#[test]
fn constants() {
    rejects(&with_main("fn g() -> u8 { 1 }\nconst C: u8 = g();"), NOT_CONSTANT);
    rejects(&with_main("const C: u8 = { let x = 1; x };"), NOT_CONSTANT);
    rejects(&with_main("const C: u8 = 255 + 1;"), CONST_DOMAIN);
    rejects(&with_main("const C: i32 = 1 / 0;"), CONST_DOMAIN);
    rejects(&with_main("const C: i8 = -128 / -1;"), CONST_DOMAIN);
    rejects(&with_main("const C: u8 = 300u16 as u8;"), CONST_DOMAIN);
    rejects(&with_main("const C: u32 = 1 << 32;"), CONST_DOMAIN);
    rejects(&with_main("const C: u8 = 0x80 << 1;"), CONST_DOMAIN);
    rejects(&with_main("const A: [u8; 2] = [1, 2];\nconst C: u8 = A[2];"), CONST_DOMAIN);
    rejects(&with_main("const C: u8 = unreachable;"), CONST_DOMAIN);
    rejects(&with_main("const C: u8 = 256;"), LITERAL_RANGE);
    rejects(&with_main("const C: u8 = true;"), TYPE_MISMATCH);
    // The soundness fixture of ch. 06 §4: never used, still rejected.
    rejects(&with_main("type Pos = u8 where self > 0;\nconst Z: [Pos; 0] = [0u8; 0];"), CONST_REFINEMENT);
    rejects(&with_main("type Pct = u8 where self <= 100;\nconst C: Pct = 101;"), CONST_REFINEMENT);
    // A field that a projection discards is still checked.
    rejects(
        &with_main("type Pct = u8 where self <= 100;\nstruct S { a: u8, b: Pct }\nconst C: u8 = S { a: 1, b: 200 }.a;"),
        CONST_REFINEMENT,
    );
    // Short-circuit and untaken branches are not evaluated...
    ok(&with_main("const C: bool = false && 1 / 0 == 1;\nconst D: u8 = if true { 1 } else { 255 + 1 };"));
    // ...but they are type-checked.
    rejects(&with_main("const D: u8 = if true { 1 } else { true };"), TYPE_MISMATCH);
}

// ---------------------------------------------------------------------------------------------
// Typing

#[test]
fn typing() {
    rejects("fn main() { let x: u8 = true; }", TYPE_MISMATCH);
    rejects("fn main() { let x: u8 = 1u16; }", TYPE_MISMATCH);
    rejects("fn main() { let x: u8 = 256; }", LITERAL_RANGE);
    rejects("fn main() { let x = -129i8; }", LITERAL_RANGE);
    rejects("fn main() { let x: u8 = -1; }", LITERAL_RANGE);
    ok("fn main() { let x = -128i8; let y: i64 = -9223372036854775808; }");
    rejects("fn main() { let x = None; }", CANNOT_INFER);
    rejects("fn main() { let x = []; }", CANNOT_INFER);
    rejects("fn main() { let x = 1u8 + 1u16; }", BAD_OPERANDS);
    rejects("fn main() { let x = 1u8; let y = -x; }", BAD_OPERANDS);
    rejects("fn main() { let x = 1u8 << 2u8; }", BAD_OPERANDS);
    rejects("fn main() { let x = true + true; }", BAD_OPERANDS);
    rejects("fn main() { let x = true < false; }", BAD_OPERANDS);
    rejects(&with_main("fn f(a: u8) {}\nfn g() { f(1, 2); }"), BAD_ARGUMENTS);
    rejects(&with_main("fn f(a: u8) {}\nfn g() { let x = 1u8; f(&x); }"), BAD_ARGUMENTS);
    rejects(&with_main("fn f(a: &u8) {}\nfn g() { let x = 1u8; f(x); }"), BAD_ARGUMENTS);
    rejects(&with_main("fn f(a: &mut u8) {}\nfn g() { let mut x = 1u8; f(&x); }"), BAD_ARGUMENTS);
    rejects("fn main() uses io { print_uint(1u8); }", TYPE_MISMATCH);
    rejects("fn main() { let x = 1u8; let y = x.f; }", BAD_PROJECTION);
    rejects("fn main() { let x = 1u8; let y = x[0]; }", BAD_PROJECTION);
    rejects("fn main() { let x = 1u8; let y = x.len(); }", BAD_PROJECTION);
    rejects(&with_main("struct S { a: u8, b: u8 }\nfn g() { let s = S { a: 1 }; }"), BAD_STRUCT_LITERAL);
    rejects(&with_main("struct S { a: u8 }\nfn g() { let s = S { a: 1, a: 2 }; }"), BAD_STRUCT_LITERAL);
    rejects(&with_main("fn f(x: u8) -> u8 { match x { 1 => 1, 1 => 2, _ => 3 } }"), BAD_PATTERN);
    rejects(&with_main("fn f(x: u8) -> u8 { match x { _ => 1, 1 => 2 } }"), BAD_PATTERN);
    rejects(&with_main("fn f(x: u8) -> u8 { match x { true => 1, _ => 2 } }"), BAD_PATTERN);
    rejects(&with_main("fn f(x: u8) -> u8 { match x { 256 => 1, _ => 2 } }"), LITERAL_RANGE);
    rejects(&with_main("fn f(x: bool) -> u8 { match x { true => 1, false => 2, _ => 3 } }"), BAD_PATTERN);
    rejects(&with_main("fn f(x: Option<u8>) -> u8 { match x { Some(v) => v } }"), NON_EXHAUSTIVE);
    rejects(&with_main("enum E { A, B }\nfn f(x: E) -> u8 { match x { E::A => 1 } }"), NON_EXHAUSTIVE);
    rejects(&with_main("fn f(x: u32) -> u8 { match x { 0 => 1 } }"), NON_EXHAUSTIVE);
    ok(&with_main("enum E { A, B }\nfn f(x: E, o: Option<u8>, b: bool) -> u8 { match x { E::A => 1, E::B => match o { Some(v) => v, None => if b { 2 } else { 3 } } } }"));
    rejects("fn main() { let x = true as u8; }", BAD_CAST);
    rejects("fn main() { let x = 1u8 as bool; }", BAD_CAST);
    rejects(&with_main("fn f(c: bool) { if c { 1 } else { 2 } f(c); }"), UNIT_EXPECTED);
    rejects(&with_main("fn f(c: bool) -> u8 { if c { 1 } }"), TYPE_MISMATCH);
    rejects(&with_main("struct S { a: [u8; 2] }\nfn f(x: S, y: S) -> bool { x == y }"), EQ_NOT_COPY);
}

#[test]
fn writability() {
    rejects("fn main() { let x = 1u8; x = 2; }", NOT_WRITABLE);
    rejects(&with_main("fn f(x: u8) { x = 2; }"), NOT_WRITABLE);
    rejects(&with_main("fn f(x: &u8) { x = 2; }"), NOT_WRITABLE);
    rejects(&with_main("fn f(x: &mut [u8], y: [u8; 2]) { x = y; }"), NOT_WRITABLE);
    rejects(&with_main("struct S { a: u8 }\nfn f(s: S) { s.a = 2; }"), NOT_WRITABLE);
    ok(&with_main("struct S { a: u8 }\nfn f(s: &mut S, t: &mut u8, a: &mut [u8]) { s.a = 2; t = 3; a[0] = 1; }"));
}

// ---------------------------------------------------------------------------------------------
// Modes

#[test]
fn modes() {
    rejects("fn main() { ghost let g = 1; let x: int = g; }", BAD_TYPE_POSITION);
    rejects("fn main() { ghost let g = 1u8; let x: u8 = g; }", SPEC_IN_EXEC);
    rejects("fn main() { ghost let g = 1u8; if g == 1 {} }", SPEC_IN_EXEC);
    rejects("fn main() { ghost let g = 1u8; g = 2; }", SPEC_IN_EXEC);
    rejects(&with_main("spec fn s(x: int) -> int { x }\nfn f() { let y = s(1); }"), SPEC_IN_EXEC);
    rejects(&with_main("fn f(x: u8) -> u8 { x }\nfn g(x: u8) ensures f(x) == x {}"), EXEC_IN_SPEC);
    rejects(&with_main("fn f(x: u8) -> u8 { x }\nfn g(x: u8) { assert f(x) == x; }"), EXEC_IN_SPEC);
    rejects(&with_main("lemma l() {}\nfn g() { l(); }"), LEMMA_OUTSIDE_PROOF);
    rejects(&with_main("lemma l() {}\nfn g() { assert l(); }"), LEMMA_OUTSIDE_PROOF);
    rejects(&with_main("fn f(x: u8) requires old(x) == x {}"), BAD_OLD);
    rejects(&with_main("spec fn s(x: int) -> int { old(x) }"), BAD_OLD);
    rejects(&with_main("fn f(x: u8) { let y = x; assert old(y) == x; }"), BAD_OLD);
    rejects(&with_main("fn f(x: u8) ensures result == x {}"), BAD_RESULT);
    rejects(&with_main("spec fn s(b: bool) -> int { if b { 1 } }"), SPEC_IF_WITHOUT_ELSE);
    rejects(&with_main("fn f(x: bool) ensures (x as u16) == 1 {}"), BAD_CAST);
    rejects(&with_main("fn f(x: u8) ensures (x as% int) == 1 {}"), SPEC_MACHINE_CAST);
    rejects(&with_main("fn f(ghost g: int) {}\nfn h() { f({ let mut z = 1; z }); }"), BAD_SPEC_BLOCK);
    // Specification-only syntax in a non-ghost argument.
    rejects(&with_main("fn f(b: bool) {}\nfn h() { f(forall |i: int| true); }"), SPEC_IN_EXEC);
}

#[test]
fn ghost_arguments_are_accepted() {
    ok(&with_main("fn f(ghost g: bool) {}\nfn h(x: u8) { f(forall |i: int| i == i); f({ let z = x; z > 0 }); }"));
}

// ---------------------------------------------------------------------------------------------
// Shimenawa

#[test]
fn moves() {
    let s = "struct B { a: [u8; 2] }\n";
    rejects(&with_main(&format!("{s}fn f(b: B) {{ let c = b; let d = b; }}")), USE_AFTER_MOVE);
    rejects(&with_main(&format!("{s}fn f(b: B, k: bool) {{ if k {{ let c = b; }} let d = b; }}")), USE_AFTER_MOVE);
    rejects(
        &with_main(&format!("{s}fn f(b: B) {{ let mut i: u8 = 0; while i < 2 decreases 2 - i {{ let c = b; i += 1; }} }}")),
        USE_AFTER_MOVE,
    );
    ok(&with_main(&format!("{s}fn f(b: B, k: bool) {{ let mut x = b; if k {{ let c = x; x = c; }} let d = x; }}")));
    rejects(&with_main(&format!("{s}fn f(b: B) {{ let c = b; assert c.a[0] == b.a[0]; }}")), USE_AFTER_MOVE);
    rejects(&with_main(&format!("{s}struct C {{ b: B }}\nfn f(c: C) {{ let x = c.b; }}")), MOVE_OUT_OF_PLACE);
    rejects(&with_main(&format!("{s}fn f(b: &B) {{ let x = b; }}")), MOVE_OUT_OF_PLACE);
    rejects(
        &with_main(&format!("{s}fn f(b: B) {{ let mut i: u8 = 0; let c = b; while i < 2 invariant b.a[0] == b.a[0] decreases 2 - i {{ i += 1; }} }}")),
        CLAUSE_UNINIT,
    );
}

#[test]
fn loans() {
    let t = "fn t(a: &mut u64, b: &mut u64) {}\nfn r(a: &u64, b: u64) {}\nfn s(a: &u64, b: &u64) {}\n";
    // The acceptance rejection fixture: the same balance twice.
    rejects(&with_main(&format!("{t}fn f() {{ let mut a: u64 = 1; t(&mut a, &mut a); }}")), LOAN_CONFLICT);
    // `f(&x, {{ x = 2; 0 }})` (ch. 06 §4 soundness fixture).
    rejects(&with_main(&format!("{t}fn f() {{ let mut x: u64 = 1; r(&x, {{ x = 2; 0 }}); }}")), LOAN_CONFLICT);
    // Whole-root exclusion: two fields of one struct.
    rejects(
        &with_main(&format!("{t}struct P {{ a: u64, b: u64 }}\nfn f() {{ let mut p = P {{ a: 1, b: 2 }}; t(&mut p.a, &mut p.b); }}")),
        LOAN_CONFLICT,
    );
    // A read in a nested sub-expression of the same argument list.
    rejects(
        &with_main("fn g(a: &mut u64, b: u64) {}\nfn f() { let mut x: u64 = 1; g(&mut x, x + 1); }"),
        LOAN_CONFLICT,
    );
    // A move and another use of the root.
    rejects(
        &with_main("struct B { a: [u8; 2] }\nfn g(b: B, c: &B) {}\nfn f(b: B) { g(b, &b); }"),
        LOAN_CONFLICT,
    );
    // A ghost argument reads its locals.
    rejects(&with_main("fn g(a: &mut u64, ghost v: int) {}\nfn f() { let mut x: u64 = 1; g(&mut x, x as int); }"), LOAN_CONFLICT);
    // A ghost argument is evaluated at call entry, after every value argument, so a local it
    // mentions (outside `old`) is treated like a shared borrow: a write of that root anywhere
    // else in the argument list is a conflict, or the ghost formal would be bound to the
    // written value rather than the one the source shows (ch. 01 §4.3 rule 4).
    let ghost_then_write = "fn f(ghost g: u32, x: u32) -> u32\n    requires g == 1\n{\n    x\n}\n\nfn main() {\n    let mut y: u32 = 1;\n    let r = f(y, { y = 5; 0 });\n}\n";
    rejects(ghost_then_write, LOAN_CONFLICT);
    let d = check_main(ghost_then_write).err().expect("rejected");
    let conflict: Vec<_> = d.iter().filter(|x| x.code == LOAN_CONFLICT).collect();
    assert_eq!(conflict.len(), 1, "{}", render(&[("src/main.mkt", ghost_then_write)], &d));
    assert!(conflict[0].message.contains("`y` is read by the ghost argument for `g`") && conflict[0].message.contains("assigned"), "{}", conflict[0].message);
    // In a nested sub-expression, and after the write in source order, too.
    rejects(&with_main("fn h(ghost g: u32, x: u32) {}\nfn f() { let mut y: u32 = 1; h(y, { if y > 0 { y = 2; } 0 }); }"), LOAN_CONFLICT);
    rejects(&with_main("fn h(x: u32, ghost g: u32) {}\nfn f() { let mut y: u32 = 1; h({ y = 2; 0 }, y); }"), LOAN_CONFLICT);
    // An exclusive borrow or a move of the root elsewhere in the list conflicts as before.
    rejects(&with_main("fn h(ghost g: u64, a: &mut u64) {}\nfn f() { let mut y: u64 = 1; h(y, &mut y); }"), LOAN_CONFLICT);
    // Next to a plain read, a shared borrow, or under `old` (a parameter's entry value), a
    // ghost mention is accepted.
    ok(&with_main("fn h(ghost g: u32, x: u32) -> u32 requires g == x { x }\nfn f() { let y: u32 = 1; let r = h(y, y); }"));
    ok(&with_main("fn h(ghost g: u64, a: &u64, b: u64) {}\nfn f() { let y: u64 = 1; h(y, &y, y + 1); }"));
    ok(&with_main("fn h(ghost g: u64, x: u64) {}\nfn f(p: &mut u64) { h(old(p), { p = 3; 0 }); }"));
    ok(&with_main(&format!("{t}fn f() {{ let mut a: u64 = 1; let mut b: u64 = 2; t(&mut a, &mut b); s(&a, &a); r(&a, a); }}")));
    rejects(&with_main(&format!("{t}fn f() {{ let a: u64 = 1; let mut b: u64 = 2; t(&mut a, &mut b); }}")), BORROW_NOT_WRITABLE);
    rejects(&with_main(&format!("{t}fn f(a: &u64, b: &mut u64) {{ t(&mut a, &mut b); }}")), BORROW_NOT_WRITABLE);
    rejects(&with_main(&format!("{t}fn f(a: u64, b: &mut u64) {{ t(&mut a, &mut b); }}")), BORROW_NOT_WRITABLE);
    ok(&with_main(&format!("{t}fn f(a: &mut u64, b: &mut u64) {{ t(&mut a, &mut b); s(&a, &b); }}")));
    // Mutable referents are invariant; shared ones may be weakened.
    let pct = "type Pct = u8 where self <= 100;\nfn m(x: &mut u8) {}\nfn n(x: &u8) {}\nfn mp(x: &mut Pct) {}\n";
    rejects(&with_main(&format!("{pct}fn f() {{ let mut p: Pct = 5; m(&mut p); }}")), LOAN_TYPE);
    rejects(&with_main(&format!("{pct}fn f() {{ let mut p: u8 = 5; mp(&mut p); }}")), LOAN_TYPE);
    ok(&with_main(&format!("{pct}fn f() {{ let mut p: Pct = 5; n(&p); mp(&mut p); }}")));
    rejects(&with_main("fn g(a: &[u8]) {}\nfn f() { let a: [u16; 2] = [1, 2]; g(&a); }"), LOAN_TYPE);
    // `&mut` calls only as a statement or the entire right-hand side.
    rejects(&with_main("fn g(a: &mut u8) -> u8 { 1 }\nfn f() { let mut x: u8 = 1; let y = g(&mut x) + 1; }"), MUT_CALL_POSITION);
    rejects(&with_main("fn g(a: &mut u8) -> u8 { 1 }\nfn h(a: u8) {}\nfn f() { let mut x: u8 = 1; h(g(&mut x)); }"), MUT_CALL_POSITION);
    ok(&with_main("fn g(a: &mut u8) -> u8 { 1 }\nfn f() { let mut x: u8 = 1; let mut y = g(&mut x); y = g(&mut x); g(&mut x); y += g(&mut x); }"));
    rejects(&with_main("const C: u8 = 1;\nfn g(a: &u8) {}\nfn f() { g(&C); }"), NOT_BORROWABLE);
}

// ---------------------------------------------------------------------------------------------
// Effects and capabilities

#[test]
fn effects() {
    rejects("fn main() { print_int(1); }", EFFECT_NOT_DECLARED);
    rejects("fn p() uses io { println(); }\nfn main() { p(); }", EFFECT_NOT_DECLARED);
    ok("fn p() uses io { println(); }\nfn main() uses io { p(); }");
    // Komainu: a declared effect outside the grant.
    let files = [("src/main.mkt", "fn main() uses io { println(); }")];
    let inputs: Vec<(&str, &[u8])> = files.iter().map(|(p, t)| (*p, t.as_bytes())).collect();
    let opts = makoto_front::Options { package: "p".into(), granted: Some(Default::default()) };
    let d = makoto_front::check_package(&inputs, &opts).err().expect("capability denied");
    assert!(d.iter().any(|x| x.code == CAPABILITY_DENIED));
    // `fn main() {}` with an empty grant is accepted (ch. 06 §4).
    let inputs: Vec<(&str, &[u8])> = vec![("src/main.mkt", b"fn main() {}")];
    assert!(makoto_front::check_package(&inputs, &opts).is_ok());
}

// ---------------------------------------------------------------------------------------------
// Totality and control flow

#[test]
fn totality() {
    rejects("fn main() { let mut i: u8 = 0; while i < 3 { i += 1; } }", LOOP_WITHOUT_DECREASES);
    rejects(&with_main("fn f(n: u8) -> u8 { if n == 0 { 0 } else { f(n - 1) } }"), RECURSION_WITHOUT_DECREASES);
    rejects(&with_main("fn f(n: u8) -> u8 decreases n { n }"), DECREASES_WITHOUT_RECURSION);
    ok(&with_main("fn f(n: u8) -> u8 decreases n { if n == 0 { 0 } else { f(n - 1) } }"));
    rejects(&with_main("#[inline(always)] fn f(n: u8) -> u8 decreases n { if n == 0 { 0 } else { f(n - 1) } }"), RECURSIVE_INLINE);
    rejects(&with_main("fn f(n: u8) { g(n); }\nfn g(n: u8) { f(n); }"), UNSUPPORTED_MUTUAL_RECURSION);
    rejects(&with_main("spec fn a(n: int) -> int { b(n) }\nspec fn b(n: int) -> int { a(n) }"), UNSUPPORTED_MUTUAL_RECURSION);
    rejects(&with_main("lemma a(n: int) { b(n); }\nlemma b(n: int) { a(n); }"), UNSUPPORTED_MUTUAL_RECURSION);
    rejects(&with_main("spec fn s(n: int) -> int { if n <= 0 { 0 } else { s(n - 1) } }"), RECURSION_WITHOUT_DECREASES);
    rejects(&with_main("spec fn s(n: int) -> int decreases n { n }"), DECREASES_WITHOUT_RECURSION);
    rejects(&with_main("spec fn s(n: int) -> int decreases n { if n <= 0 { 0 } else { s(s(n - 1)) } }"), BAD_SPEC_RECURSION);
    rejects(&with_main("spec fn s(n: int) -> int requires s(0) == 0 decreases n { if n <= 0 { 0 } else { s(n - 1) } }"), BAD_SPEC_RECURSION);
    rejects(&with_main("spec fn s(n: int) -> int decreases s(n) { if n <= 0 { 0 } else { s(n - 1) } }"), BAD_SPEC_RECURSION);
    rejects(
        &with_main("spec fn s(n: int) -> int requires forall |i: int| i == i decreases n { if n <= 0 { 0 } else { s(n - 1) } }"),
        BAD_SPEC_RECURSION,
    );
    // Accepted (ch. 06 §4): the range is on the binder.
    ok(&with_main("spec fn any(n: int) -> bool decreases n { n > 0 && exists |i in 0..n| any(i) }"));
    rejects(&with_main("lemma l(n: int) { l(n); }"), RECURSION_WITHOUT_DECREASES);
    rejects(&with_main("lemma l(n: int) decreases n {}"), DECREASES_WITHOUT_RECURSION);
}

#[test]
fn unreachable_code_and_returns() {
    rejects(&with_main("fn f() -> u8 { return 1; let x = 2; }"), UNREACHABLE_CODE);
    rejects(&with_main("fn f() { unreachable; assert false; }"), UNREACHABLE_CODE);
    rejects(&with_main("fn f(c: bool) -> u8 { if c { return 1; } else { return 2; } 3 }"), UNREACHABLE_CODE);
    // A `while` whose head never falls through, with a non-empty body (ch. 06 §4).
    rejects(&with_main("fn f() -> u8 { while ({ return 1; }) decreases 0 { let x = 1; } }"), UNREACHABLE_CODE);
    ok(&with_main("fn f() -> u8 { while ({ return 1; }) decreases 0 {} }"));
    rejects(&with_main("fn g(a: u8, b: u8) {}\nfn f() { g(unreachable, 1); }"), UNREACHABLE_CODE);
    rejects(&with_main("fn f(c: bool) -> u8 { if c { return 1; } }"), TYPE_MISMATCH);
    rejects(&with_main("fn f(c: bool) -> u8 { if c { return 1; } let y = 2; }"), MISSING_RETURN);
    rejects(&with_main("fn f() -> u8 { return; }"), MISSING_RETURN);
    ok(&with_main("fn f(c: bool) -> u8 { if c { return 1; } else { return 2; } }"));
    ok(&with_main("fn f(c: bool) -> u8 { if c { return 1; } 2 }"));
}

// ---------------------------------------------------------------------------------------------
// main, tests, examples

#[test]
fn main_and_tests() {
    rejects("fn f() {}", BAD_MAIN);
    rejects("fn main(x: u8) {}", BAD_MAIN);
    rejects("fn main() -> u16 { 0 }", BAD_MAIN);
    rejects("fn main() requires true {}", BAD_MAIN);
    rejects("const main: u8 = 1;", BAD_MAIN);
    ok("fn main() -> u8 { 3 }");
    rejects_files(&[("src/main.mkt", "mod a;"), ("src/a.mkt", "pub fn main() {}")], BAD_MAIN);
    rejects(&with_main("#[test]\nfn t(x: u8) {}"), BAD_TEST);
    rejects(&with_main("#[test]\nfn t() -> u8 { 1 }"), BAD_TEST);
    rejects(&with_main("#[test]\nfn t() requires true {}"), BAD_TEST);
}

#[test]
fn examples() {
    let f = "fn f(x: u8, y: &mut u8) -> u8 { x }\nfn u() {}\nspec fn s(x: int) -> int { x }\n";
    rejects(&with_main(&format!("{f}example s(1) == 1;")), BAD_EXAMPLE);
    rejects(&with_main(&format!("{f}example f(1) == 1;")), BAD_EXAMPLE);
    rejects(&with_main(&format!("{f}example f(1, 2) == 1;")), BAD_EXAMPLE);
    rejects(&with_main(&format!("{f}example f(1 => 2, 2 => 2) == 1;")), BAD_EXAMPLE);
    rejects(&with_main(&format!("{f}example f(1, 2 => 2);")), BAD_EXAMPLE);
    rejects(&with_main(&format!("{f}example u() == ();")), BAD_EXAMPLE);
    rejects(&with_main(&format!("{f}example f(1, 2 => 2) == true;")), TYPE_MISMATCH);
    rejects(&with_main(&format!("{f}example f(1, 2 => 2) == 256;")), LITERAL_RANGE);
    ok(&with_main(&format!("{f}example f(1, 2 => 2) == 1;\nexample f(1, 2 => 3) != 1;\nexample u();\nexample u() != ();")));
}
