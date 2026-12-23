//! Parser corpus: every production and every ambiguity resolved by `kotowari/01-language.md`
//! §2, positive and negative.

mod common;

use common::*;
use makoto_base::FileId;
use makoto_syntax::ast::{ExprKind, ItemKind, StmtKind};
use makoto_syntax::{codes, debug, decode_source, parse_file, profile, FileRole};

const IMPL: FileRole = FileRole::Impl;
const SPEC: FileRole = FileRole::Spec;
const PROOF: FileRole = FileRole::Proof;

#[test]
fn corpus_and_fixtures_parse_cleanly() {
    for (name, src) in CORPUS {
        let (role, _) = FileRole::from_path(name).unwrap();
        ok(role, src);
    }
    let fixtures = fixtures();
    assert!(fixtures.len() >= 21, "fixtures of all seven acceptance packages are present");
    for (path, role, src) in fixtures {
        let (_, d) = parse_file(FileId(0), role, &src);
        assert!(d.is_empty(), "{}:\n{}", path.display(), render(&src, &d));
    }
}

#[test]
fn example_observation_words_are_contextual() {
    ok(IMPL, "fn admits(forbids: bool) -> bool { forbids }");
    for op in ["admits", "forbids", "==", "!="] {
        let tree = ok(SPEC, &format!("example admits(forbids) {op} 3;"));
        assert!(tree.contains(&format!("({op} (spec 3))")), "{tree}");
        assert!(!errs(SPEC, &format!("example f() {op};")).is_empty());
    }
    assert!(!errs(SPEC, "example f(1) admit 2;").is_empty());
}

#[test]
fn unroll_is_an_argument_free_attribute_on_one_executable_loop() {
    assert_eq!(exec_stmt("#[unroll] while true {}"), "(unroll-while true (block))");
    assert_eq!(exec_stmt("while true {}"), "(while true (block))");
    for bad in [
        "#[unroll(always)] while true {}",
        "#[unroll] #[unroll] while true {}",
        "#[unroll] let x = 0;",
        "#[unroll] return;",
    ] {
        assert!(exec_errs(bad).iter().any(|code| code == codes::BAD_ATTRIBUTE), "{bad}");
    }
    assert!(errs(IMPL, "#[unroll] fn f() {}").iter().any(|code| code == codes::BAD_ATTRIBUTE));
}

#[test]
fn file_roles_from_paths() {
    assert_eq!(FileRole::from_path("src/main.mkt"), Some((IMPL, "main")));
    assert_eq!(FileRole::from_path("src/codec.spec.mkt"), Some((SPEC, "codec")));
    assert_eq!(FileRole::from_path("src/codec.proof.mkt"), Some((PROOF, "codec")));
    assert_eq!(FileRole::from_path("src/.mkt"), None);
    assert_eq!(FileRole::from_path("src/notes.txt"), None);
}

#[test]
fn precedence_levels() {
    assert_eq!(spec_expr("a + b * c"), "(+ a (* b c))");
    assert_eq!(spec_expr("a - b - c"), "(- (- a b) c)");
    assert_eq!(spec_expr("a ==> b ==> c"), "(==> a (==> b c))");
    assert_eq!(spec_expr("a ==> b <==> c ==> d"), "(<==> (==> a b) (==> c d))");
    assert_eq!(spec_expr("a || b && c"), "(|| a (&& b c))");
    assert_eq!(spec_expr("a && b == c"), "(&& a (== b c))");
    assert_eq!(spec_expr("a < b | c"), "(< a (| b c))");
    assert_eq!(spec_expr("a | b ^ c & d"), "(| a (^ b (& c d)))");
    assert_eq!(spec_expr("a & b << 2"), "(& a (<< b 2))");
    assert_eq!(spec_expr("a << b + c"), "(<< a (+ b c))");
    assert_eq!(spec_expr("a + b * c as int"), "(+ a (* b (as c int)))");
    assert_eq!(spec_expr("-a as int"), "(as (neg a) int)");
    assert_eq!(spec_expr("!a.len()"), "(not (len a))");
    assert_eq!(spec_expr("a +% b *% c -% d"), "(-% (+% a (*% b c)) d)");
    assert_eq!(spec_expr("x <<% 3 >> 1"), "(>> (<<% x 3) 1)");
    assert_eq!(spec_expr("a[i].f[j]"), "(index (. (index a i) f) j)");
    assert_eq!(exec_expr("x as% u8 as u16"), "(as (as% x u8) u16)");
    assert_eq!(exec_expr("a / b % c"), "(% (/ a b) c)");
    assert_eq!(exec_expr("-(a - b)"), "(neg (paren (- a b)))");
}

#[test]
fn quantifier_bars_and_bounded_binders() {
    // The upper endpoint ends at the first single `|`; the body may use `|`.
    assert_eq!(
        spec_expr("forall |i in 0..n| a[i] | b == c"),
        "(forall (binders (i in 0 n)) (== (| (index a i) b) c))"
    );
    // A parenthesised bitwise-or endpoint.
    assert_eq!(spec_expr("forall |i in 0..(a | b)| p(i)"), "(forall (binders (i in 0 (paren (| a b)))) (call p i))");
    // `||` is always one token, so it continues an endpoint.
    assert_eq!(spec_expr("forall |i in 0..a || b| p(i)"), "(forall (binders (i in 0 (|| a b))) (call p i))");
    // The lower endpoint extends to the first `..`.
    assert_eq!(spec_expr("exists |i in a | b..c| p(i)"), "(exists (binders (i in (| a b) c)) (call p i))");
    // Nested quantifiers and dependent bounds.
    assert_eq!(
        spec_expr("forall |i: int, j in i..n| exists |k in i..j| k == i || k == j"),
        "(forall (binders (i int) (j in i n)) (exists (binders (k in i j)) (|| (== k i) (== k j))))"
    );
    // The body extends to the enclosing delimiter.
    assert_eq!(
        spec_expr("a && forall |x: int| p(x) ==> q(x)"),
        "(&& a (forall (binders (x int)) (==> (call p x) (call q x))))"
    );
    assert_eq!(spec_expr("(forall |x: int| p(x)) && q"), "(&& (paren (forall (binders (x int)) (call p x))) q)");
    assert_eq!(spec_expr("forall |s: Seq<Seq<int>>| s.len() >= 0"), "(forall (binders (s (Seq (Seq int)))) (>= (len s) 0))");
    assert_eq!(spec_errs("forall |i: int, i: int| true"), [codes::DUPLICATE_BINDER]);
    assert_eq!(spec_errs("forall || true"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(spec_errs("forall |i| true"), [codes::UNEXPECTED_TOKEN]);
}

#[test]
fn quantifier_body_ends_at_by() {
    let s = exec_stmt("assert forall |x: int| x > 0 ==> x >= 1 by { assert true; };");
    assert_eq!(
        s,
        "(assert (spec (forall (binders (x int)) (==> (> x 0) (>= x 1)))) (by (proof-block (assert (spec true)))))"
    );
}

#[test]
fn comparison_chains() {
    assert_eq!(spec_expr("0 <= i < n"), "(chain 0 <= i < n)");
    assert_eq!(spec_expr("0 <= i <= j < a.len()"), "(chain 0 <= i <= j < (len a))");
    assert_eq!(spec_expr("a == b != c"), "(chain a == b != c)");
    assert_eq!(spec_expr("a < b"), "(< a b)");
    assert_eq!(spec_expr("(a < b) == c"), "(== (paren (< a b)) c)");
    assert_eq!(exec_expr("(a < b) == c"), "(== (paren (< a b)) c)");
    assert_eq!(exec_errs("let v = 0 <= i < n;"), [codes::EXEC_COMPARISON_CHAIN]);
    assert_eq!(exec_errs("let v = a == b == c;"), [codes::EXEC_COMPARISON_CHAIN]);
    assert_eq!(spec_errs("a <==> b <==> c"), [codes::IFF_CHAIN]);
    // A context-neutral call argument may hold a chain; the front end decides.
    assert_eq!(exec_expr("f(0 <= i < n)"), "(call f (chain 0 <= i < n))");
}

#[test]
fn closing_type_angles_are_split() {
    let f = ok(SPEC, "spec fn f(s: Seq<Seq<u8>>) -> Option<Seq<u8>> { None }");
    assert!(f.contains("(param s (Seq (Seq u8)))"), "{f}");
    assert!(f.contains("(ret (Option (Seq u8)))"), "{f}");
    assert_eq!(exec_stmt("let x: Option<u8>= None;"), "(let x (: (Option u8)) None)");
    assert_eq!(
        exec_stmt("ghost let m: Seq<Seq<int>>= Seq::empty();"),
        "(ghost-let m (: (Seq (Seq int))) (spec Seq::empty()))"
    );
    assert_eq!(spec_expr("forall |m: Seq<Seq<Seq<int>>>| true"), "(forall (binders (m (Seq (Seq (Seq int))))) true)");
    // `<` after a type that is not `Option`/`Seq` is a comparison; `>>` after a cast a shift.
    assert_eq!(exec_expr("(x as u8) < y"), "(< (paren (as x u8)) y)");
    assert_eq!(spec_expr("x as int < y"), "(< (as x int) y)");
    assert_eq!(exec_expr("x as u8 >> 1"), "(>> (as x u8) 1)");
}

#[test]
fn braceless_clauses_and_conditions() {
    assert_eq!(
        ok(IMPL, "fn f(x: u8) -> u8 requires x > 0 ensures result == x { x }"),
        "(file impl (item (fn f (params (param x u8)) (ret u8) (clauses (requires (spec (> x 0))) \
         (ensures (spec (== result x)))) (body (block (tail x))))))"
    );
    assert_eq!(
        exec_stmt("while i < n invariant i <= n decreases n - i, 0 { i += 1; }"),
        "(while (< i n) (clauses (invariant (spec (<= i n))) (decreases (spec (- n i)) (spec 0))) \
         (block (+= i 1)))"
    );
    // Struct literals are not allowed undelimited in a condition: `S` ends it.
    assert_eq!(exec_errs("if x == S { a: 1 } { }"), [codes::UNEXPECTED_TOKEN]);
    // (`{ a: 1 }` becomes the body, and the real body a stray block.)
    assert_eq!(errs(IMPL, "fn f(s: S) requires s == S { a: 1 } {}"), [codes::UNEXPECTED_TOKEN, codes::EXPECTED_ITEM]);
    // … but are inside parentheses, call arguments, brackets and nested braces.
    exec_stmt("if x == (S { a: 1 }) { }");
    exec_stmt("if f(S { a: 1 }) { }");
    exec_stmt("if a[S { a: 1 }.a] { }");
    exec_stmt("while p { }");
    exec_stmt("if c { S { a: 1 } } else { T {} };");
    ok(IMPL, "fn f(s: S) requires s == (S { a: 1 }) {}");
    // `if` and `match` consume their own braces.
    assert_eq!(
        ok(SPEC, "pub fn f(x: Option<u8>) -> u8 ensures match result { 0 => x == None, _ => true };"),
        "(file spec (item pub (fn f (params (param x (Option u8))) (ret u8) (clauses (ensures (spec \
         (match result (arm 0 (== x None)) (arm _ true))))))))"
    );
    ok(IMPL, "fn f(c: bool) -> u8 ensures if c { result == 1 } else { result == 2 } { 1 }");
    // A block as a whole condition or clause operand must be parenthesised.
    assert_eq!(errs(IMPL, "fn f() requires { true } {}"), [codes::BLOCK_CONDITION]);
    assert_eq!(exec_errs("if { true } { }"), [codes::BLOCK_CONDITION]);
    assert_eq!(exec_errs("while { true } { }"), [codes::BLOCK_CONDITION]);
    ok(IMPL, "fn f() requires ({ true }) {}");
    // A clause must be followed by another clause, the body or `;`.
    assert_eq!(errs(IMPL, "fn f() requires a b {}"), [codes::UNEXPECTED_TOKEN]);
}

#[test]
fn statements_and_tails() {
    assert_eq!(
        exec_block("{ if c { 1 } else { 2 } }"),
        "(block (tail (if c (block (tail 1)) (else (block (tail 2))))))"
    );
    assert_eq!(exec_block("{ if c { f(); } g() }"), "(block (expr-nosemi (if c (block (expr (call f))))) (tail (call g)))");
    // A block-like expression is continued by infix operators.
    assert_eq!(
        exec_block("{ if c { 1 } else { 2 } + 1 }"),
        "(block (tail (+ (if c (block (tail 1)) (else (block (tail 2)))) 1)))"
    );
    assert_eq!(exec_block("{ while c { } 1 }"), "(block (while c (block)) (tail 1))");
    assert_eq!(exec_block("{ { 1 } }"), "(block (tail (block (tail 1))))");
    assert_eq!(exec_block("{ match x { _ => {} } y }"), "(block (expr-nosemi (match x (arm _ (block)))) (tail y))");
    assert_eq!(exec_block("{ if c { 1 } else { 2 }; 3 }"), "(block (expr (if c (block (tail 1)) (else (block (tail 2))))) (tail 3))");
    assert_eq!(exec_block("{ f(); }"), "(block (expr (call f)))");
    assert_eq!(exec_block("{ return; }"), "(block (return))");
    assert_eq!(exec_block("{ unreachable }"), "(block (tail unreachable))");
    // Assignment and `return` are statements and need `;`.
    assert_eq!(exec_errs("x = 1"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(exec_errs("return 1"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(exec_errs("f() g();"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(exec_errs(";"), [codes::UNEXPECTED_TOKEN]);
    // A `;` missing at the end of a line is reported once and the parse goes on.
    assert_eq!(exec_errs("let a = 1\nlet b = 2;"), [codes::MISSING_SEMICOLON]);
    assert_eq!(exec_errs("let x;"), [codes::LET_WITHOUT_INIT]);
    // 0.2 (ch. 01 §8.2): `let Pattern = e;`, so `_` discards the value.
    assert_eq!(exec_stmt("let _ = 1;"), "(let-pat _ 1)");
    assert_eq!(exec_errs("g() = 1;"), [codes::NOT_A_PLACE]);
    assert_eq!(exec_errs("(x) = 1;"), [codes::NOT_A_PLACE]);
    assert_eq!(exec_stmt("a[i].f = 1;"), "(= (. (index a i) f) 1)");
    assert_eq!(exec_stmt("x <<= 2;"), "(<<= x 2)");
}

#[test]
fn match_arms_and_commas() {
    assert_eq!(
        exec_expr("match x { 1 => a, 2 => { b } 3 => c }"),
        "(match x (arm 1 a) (arm 2 (block (tail b))) (arm 3 c))"
    );
    // A block arm ends at its `}`, so a following negative literal pattern is a new arm.
    assert_eq!(exec_expr("match x { 1 => { a } -1 => b, }"), "(match x (arm 1 (block (tail a))) (arm -1 b))");
    assert_eq!(
        exec_expr("match x { 1 => if c { a } else { b }, _ => d }"),
        "(match x (arm 1 (if c (block (tail a)) (else (block (tail b))))) (arm _ d))"
    );
    assert_eq!(
        exec_expr("match o { Some(v) => v, Some(_) => 0, None => 1 }"),
        "(match o (arm (Some v) v) (arm (Some _) 0) (arm None 1))"
    );
    assert_eq!(exec_expr("match c { E::A => true, false => false }"), "(match c (arm E::A true) (arm false false))");
    assert_eq!(exec_errs("let v = match x { 1 => a 2 => b };"), [codes::MISSING_ARM_COMMA]);
    assert_eq!(exec_errs("let v = match x { 1 => if c { a } else { b } 2 => b };"), [codes::MISSING_ARM_COMMA]);
    assert_eq!(exec_errs("let v = match x { _ => return };"), [codes::ARM_NEEDS_BLOCK]);
    assert_eq!(exec_errs("match x { _ => y = 1 }"), [codes::ARM_NEEDS_BLOCK]);
    assert_eq!(exec_errs("match x { y => 1 }"), [codes::BAD_PATTERN]);
    // 0.2 (ch. 01 §8.2): nested patterns, or-patterns and inclusive ranges; a half-open range
    // is still not a pattern.
    assert_eq!(
        exec_expr("match x { Some(Some(y)) => 1, Some(1) => 2, 1 | 2 => 3, 4..=5 => 4 }"),
        "(match x (arm (Some (Some y)) 1) (arm (Some 1) 2) (arm (or 1 2) 3) (arm (range 4 5) 4))"
    );
    assert_eq!(exec_errs("match x { 1..5 => 1 }"), [codes::BAD_PATTERN]);
}

#[test]
fn wrapping_operators() {
    assert_eq!(exec_expr("x as% u8"), "(as% x u8)");
    assert_eq!(exec_expr("x <<% 3"), "(<<% x 3)");
    assert_eq!(exec_expr("x +% y -% z *% w"), "(-% (+% x y) (*% z w))");
    assert_eq!(exec_errs("x +%= 1;"), [codes::WRAPPING_COMPOUND_ASSIGN]);
    assert_eq!(exec_errs("x <<%= 1;"), [codes::WRAPPING_COMPOUND_ASSIGN]);
    assert_eq!(exec_errs("let v = x as % u8;"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(exec_errs("let v = x << % 3;"), [codes::UNEXPECTED_TOKEN]);
}

#[test]
fn integer_bounds_and_literals() {
    assert_eq!(exec_expr("i32::MIN"), "i32::MIN");
    assert_eq!(exec_expr("u64::MAX - 1"), "(- u64::MAX 1)");
    assert_eq!(exec_expr("usize::MAX"), "usize::MAX");
    assert_eq!(exec_expr("-128i8"), "(neg 128i8)");
    assert_eq!(exec_errs("let v = i32::3;"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(exec_errs("let v = i32;"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(exec_errs("let v = Option;"), [codes::UNEXPECTED_TOKEN]);
    let (f, _) = parse_file(FileId(0), IMPL, "const X: u64 = 0xFFFF_FFFF_FFFF_FFFFu64;");
    let ItemKind::Const(c) = &f.items[0].kind else { panic!() };
    let ExprKind::Int(lit) = &c.value.kind else { panic!() };
    assert_eq!(lit.value, "18446744073709551615");
    assert_eq!(lit.text, "0xFFFF_FFFF_FFFF_FFFFu64");
    assert_eq!(lit.suffix, Some(makoto_syntax::ast::IntSuffix::Machine(makoto_syntax::ast::IntType::U64)));
}

#[test]
fn examples() {
    assert_eq!(
        ok(SPEC, "example f(a => b, c) != v;"),
        "(file spec (item (example f (arg (spec a) (=> (spec b))) (arg (spec c)) (!= (spec v)))))"
    );
    assert_eq!(ok(SPEC, "example m::g();"), "(file spec (item (example m::g)))");
    // A nested `match` consumes its own arrows.
    assert_eq!(
        ok(SPEC, "example f(match x { E::A => 1, _ => 2 } => 3) == 4;"),
        "(file spec (item (example f (arg (spec (match x (arm E::A 1) (arm _ 2))) (=> (spec 3))) (== (spec 4)))))"
    );
    assert_eq!(errs(SPEC, "example f(&x);"), [codes::MISPLACED_BORROW]);
    assert_eq!(errs(SPEC, "example f(x) == result;"), [codes::MISPLACED_RESULT]);
}

#[test]
fn spec_and_proof_constructs() {
    assert_eq!(spec_expr("old(a[i]) + 1"), "(+ (old (index a i)) 1)");
    assert_eq!(spec_expr("s.update(0, 1).subrange(0, 2)"), "(subrange (update s 0 1) 0 2)");
    assert_eq!(spec_expr("s.push(1).concat(Seq::empty())"), "(concat (push s 1) Seq::empty())");
    assert_eq!(spec_expr("{ let x: int = 1; let y = x; y }"), "(block (let x (: int) 1) (let y x) (tail y))");
    assert_eq!(spec_expr("if a { b } else { c }"), "(if a (block (tail b)) (else (block (tail c))))");
    assert_eq!(spec_expr("[1, 2] == [0; 2]"), "(== (array 1 2) (repeat 0 2))");
    assert_eq!(spec_expr("P { x: 1, y: Some(2) }.x"), "(. (struct-lit P (x 1) (y (Some 2))) x)");
    assert_eq!(
        ok(PROOF, "lemma l(x: int) ensures x == x { let y = x; l2(y, x,); if y > 0 { assert y > 0 by arith; } else if y < 0 {} else { assume y == 0; } match y { 0 => {}, _ => { assert true by unfold(f, m::g); } } }"),
        "(file proof (item (lemma l (params (param x int)) (clauses (ensures (spec (== x x)))) (body \
         (proof-block (let y (spec x)) (lemma-call l2 (spec y) (spec x)) (proof-if (spec (> y 0)) \
         (proof-block (assert (spec (> y 0)) (by arith))) (else (proof-if (spec (< y 0)) (proof-block) \
         (else (proof-block (assume (spec (== y 0)))))))) (proof-match (spec y) (arm 0 (proof-block)) \
         (arm _ (proof-block (assert (spec true) (by (unfold f m::g)))))))))))"
    );
    assert_eq!(exec_stmt("ghost let s = a;"), "(ghost-let s (spec a))");
    assert_eq!(exec_stmt("proof { lemma1(a); }"), "(proof (proof-block (lemma-call lemma1 (spec a))))");
    assert_eq!(exec_stmt("assume x > 0;"), "(assume (spec (> x 0)))");
    assert_eq!(ok(IMPL, "type P = u8 where self <= 100;"), "(file impl (item (type P u8 (where (spec (<= self 100))))))");
    assert_eq!(errs(PROOF, "lemma l() { x + 1; }"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(errs(PROOF, "lemma l() { ghost let x = 1; }"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(errs(PROOF, "lemma l() { let mut x = 1; }"), [codes::IMMUTABLE_GHOST]);
    assert_eq!(errs(PROOF, "lemma l() { l(&x); }"), [codes::MISPLACED_BORROW]);
    assert_eq!(errs(PROOF, "lemma l() { match x { _ => 1 } }"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(errs(PROOF, "lemma l() -> int {}"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(errs(PROOF, "axiom a() {}"), [codes::UNEXPECTED_TOKEN]);
}

#[test]
fn calls_borrows_and_strings() {
    assert_eq!(exec_expr("f(&x, &mut y.z, w)"), "(call f (& x) (&mut (. y z)) w)");
    assert_eq!(exec_expr("m::f()"), "(call m::f)");
    assert_eq!(exec_stmt("print_str(\"a\\n\");"), "(expr (call print_str \"a\\n\"))");
    assert_eq!(exec_errs("let s = \"x\";"), [codes::Unsupported::StringValues.code()]);
    assert_eq!(exec_errs("print_str(\"x\" );"), Vec::<String>::new());
    // 0.2 (ch. 01 §8.1): a string literal is a whole call argument of any call.
    assert_eq!(exec_errs("f(\"x\");"), Vec::<String>::new());
    assert_eq!(exec_errs("f(\"x\" == y);"), [codes::Unsupported::StringValues.code()]);
    assert_eq!(exec_errs("let x = 1 + &y;"), [codes::MISPLACED_BORROW]);
    assert_eq!(exec_errs("assert g(&x);"), [codes::MISPLACED_BORROW]);
    assert_eq!(exec_errs("g(&(a + b));"), [codes::NOT_A_PLACE]);
    assert_eq!(exec_errs("g(&f());"), [codes::NOT_A_PLACE]);
    // 0.2: `*` dereferences a `Box` or a receiver.
    assert_eq!(exec_expr("*x + 1"), "(+ (deref x) 1)");
}

#[test]
fn spec_only_syntax_in_exec_contexts() {
    for src in [
        "let x = forall |i: int| true;",
        "let x = a ==> b;",
        "let x = a <==> b;",
        "let y = old(x);",
        "let y = Seq::empty();",
        "let y = result;",
    ] {
        assert_eq!(exec_errs(src), [codes::SPEC_ONLY_IN_EXEC], "{src}");
    }
    assert_eq!(errs(SPEC, "spec fn f() -> int { unreachable }"), [codes::EXEC_ONLY_IN_SPEC]);
    // Context-neutral arguments accept specification syntax.
    exec_stmt("f(x, forall |i: int| i == i, old(y), s.push(1));");
    // 0.2: in executable positions `push`, `update`, `concat` and `subrange` are method calls
    // (of `Vec`, for example); `len()` stays the built-in.
    assert_eq!(exec_expr("s.push(1)"), "(method s push 1)");
    assert_eq!(exec_expr("s.update(0, 1).len()"), "(len (method s update 0 1))");
}

#[test]
fn result_and_self_placement() {
    assert_eq!(errs(IMPL, "fn f() -> u8 requires result > 0 { 0 }"), [codes::MISPLACED_RESULT]);
    assert_eq!(errs(IMPL, "fn f(x: u8) -> u8 ensures old(result) == x { x }"), [codes::MISPLACED_RESULT]);
    assert_eq!(errs(PROOF, "lemma l() ensures result == 1 {}"), [codes::MISPLACED_RESULT]);
    assert_eq!(errs(IMPL, "fn f() -> u8 { assert result == 0; 0 }"), [codes::MISPLACED_RESULT]);
    assert_eq!(errs(IMPL, "fn f() ensures self == 1 {}"), [codes::MISPLACED_SELF]);
    assert_eq!(errs(IMPL, "type T = u8 where result == 1;"), [codes::MISPLACED_RESULT]);
    assert!(errs(IMPL, "fn f() -> u8 ensures result == 0 ensures forall |i: int| result == result { 0 }").is_empty());
}

#[test]
fn clauses_per_item_kind() {
    assert_eq!(errs(SPEC, "spec fn f() -> int ensures true { 1 }"), [codes::CLAUSE_NOT_ALLOWED]);
    assert_eq!(errs(SPEC, "spec fn f() -> int uses io { 1 }"), [codes::CLAUSE_NOT_ALLOWED]);
    assert_eq!(errs(PROOF, "axiom a() decreases 1;"), [codes::CLAUSE_NOT_ALLOWED]);
    assert_eq!(errs(PROOF, "lemma l() uses io {}"), [codes::CLAUSE_NOT_ALLOWED]);
    assert_eq!(errs(IMPL, "fn f() invariant true {}"), [codes::CLAUSE_NOT_ALLOWED]);
    assert_eq!(exec_errs("while c requires true {}"), [codes::CLAUSE_NOT_ALLOWED]);
    assert_eq!(errs(IMPL, "fn f() uses io uses io {}"), [codes::DUPLICATE_CLAUSE]);
    assert_eq!(errs(IMPL, "fn f() decreases 1 decreases 2 {}"), [codes::DUPLICATE_CLAUSE]);
    assert_eq!(errs(IMPL, "fn f() uses foo {}"), [codes::BAD_EFFECT]);
    assert_eq!(errs(IMPL, "fn f() uses io, io {}"), [codes::BAD_EFFECT]);
    assert_eq!(errs(IMPL, "fn f() uses ffi {}"), [codes::Unsupported::Effect.code()]);
    ok(IMPL, "fn f() uses alloc, thread {}");
    assert_eq!(errs(SPEC, "spec fn f() { 1 }"), [codes::UNEXPECTED_TOKEN]);
    ok(IMPL, "fn f() requires a ensures b requires c decreases d uses io ensures e {}");
}

#[test]
fn items_attributes_and_modifiers() {
    assert_eq!(
        ok(IMPL, "#[derive(Copy)] pub struct P { pub x: u8, y: [u8; 2] }"),
        "(file impl (item (attr derive Copy) pub (struct P (pub-field x u8) (field y (array u8 2)))))"
    );
    assert_eq!(ok(IMPL, "enum E { A, B, }"), "(file impl (item (enum E A B)))");
    assert_eq!(ok(IMPL, "mod m; use m::x;"), "(file impl (item (mod m)) (item (use m x)))");
    assert_eq!(ok(IMPL, "#[test] fn t() {}"), "(file impl (item (attr test) (fn t (params) (body (block)))))");
    assert_eq!(
        ok(IMPL, "#[inline(always)] fn f() {}"),
        "(file impl (item (attr inline always) (fn f (params) (body (block)))))"
    );
    assert_eq!(ok(IMPL, "const N: usize = 4;"), "(file impl (item (const N usize 4)))");
    assert_eq!(
        ok(IMPL, "fn f(ghost g: int, r: &mut [u8], s: &[u8; 4], t: &P) {}"),
        "(file impl (item (fn f (params (ghost-param g int) (param r (slice-mut u8)) (param s (ref (array u8 4))) \
         (param t (ref P))) (body (block)))))"
    );
    assert_eq!(errs(IMPL, "#[inline] fn f() {}"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(IMPL, "#[inline(never)] fn f() {}"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(IMPL, "#[inline(always, always)] fn f() {}"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(IMPL, "#[inline(always)] #[inline(always)] fn f() {}"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(IMPL, "#[inline(always)] struct S {}"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(SPEC, "#[inline(always)] fn f();"), [codes::BAD_ATTRIBUTE]);
    // [0.2] D-212: an exec function definition, no arguments, once, never with inlining.
    assert_eq!(
        ok(IMPL, "#[clear_registers] fn f() {}"),
        "(file impl (item (attr clear_registers) (fn f (params) (body (block)))))"
    );
    assert_eq!(errs(IMPL, "#[clear_registers(all)] fn f() {}"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(IMPL, "#[clear_registers] #[clear_registers] fn f() {}"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(IMPL, "#[clear_registers] struct S {}"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(SPEC, "#[clear_registers] fn f();"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(IMPL, "#[clear_registers] #[inline(always)] fn f() {}"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(IMPL, "#[inline(always)] #[clear_registers] fn f() {}"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(IMPL, "#[test] struct S {}"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(IMPL, "#[derive(Debug)] struct S {}"), [codes::Unsupported::Macros.code()]);
    assert_eq!(errs(IMPL, "#[derive(Copy)] fn f() {}"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(IMPL, "#[test(x)] fn f() {}"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(IMPL, "#[test] #[test] fn f() {}"), [codes::BAD_ATTRIBUTE]);
    assert_eq!(errs(IMPL, "#[test] mod m;"), [codes::MODIFIER_NOT_ALLOWED]);
    assert_eq!(errs(IMPL, "pub example f();"), [codes::MODIFIER_NOT_ALLOWED]);
    assert_eq!(errs(IMPL, "pub mod m;"), [codes::MODIFIER_NOT_ALLOWED]);
    assert_eq!(errs(IMPL, "enum E {}"), [codes::EMPTY_ENUM]);
    assert_eq!(errs(IMPL, "enum E { A = 1 }"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(errs(IMPL, "struct S;"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(errs(IMPL, "let x = 1;"), [codes::EXPECTED_ITEM]);
    assert_eq!(errs(IMPL, "fn f(mut x: u8) {}"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(errs(IMPL, "use m;"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(errs(IMPL, "use m::*;"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(errs(IMPL, "fn f() { ghost let mut x = 1; }"), [codes::IMMUTABLE_GHOST]);
    assert_eq!(errs(IMPL, "fn f() { assert x by magic; }"), [codes::UNKNOWN_HINT]);
    assert_eq!(errs(IMPL, "fn f() { assert x by; }"), [codes::UNKNOWN_HINT]);
    assert_eq!(errs(IMPL, "fn f(a: [u8; 2]) { let n = a.len(1); }"), [codes::BUILTIN_ARITY]);
    assert_eq!(errs(SPEC, "spec fn f(s: Seq<u8>) -> Seq<u8> { s.push() }"), [codes::BUILTIN_ARITY]);
    assert_eq!(errs(SPEC, "spec fn f(s: Seq<u8>) -> Seq<u8> { s.update(1) }"), [codes::BUILTIN_ARITY]);
    assert_eq!(errs(SPEC, "spec fn f() -> int { let x = 1; }"), [codes::BAD_SPEC_BLOCK]);
    assert_eq!(errs(SPEC, "spec fn f() -> int { assert true; 1 }"), [codes::BAD_SPEC_BLOCK]);
    assert_eq!(errs(SPEC, "spec fn f() -> int { 1; }"), [codes::BAD_SPEC_BLOCK]);
    assert_eq!(errs(SPEC, "spec fn f() -> int { let mut x = 1; x }"), [codes::BAD_SPEC_BLOCK]);
    assert_eq!(errs(SPEC, "spec fn f(x: &u8) -> int { 1 }"), [codes::MISPLACED_REFERENCE_TYPE]);
    assert_eq!(errs(IMPL, "fn f(x: [u8]) {}"), [codes::MISPLACED_REFERENCE_TYPE]);
}

#[test]
fn file_role_restrictions() {
    ok(SPEC, "pub spec fn s() -> int { 1 } type T = u8; struct S {} enum E { A } const C: u8 = 1; \
              use m::x; pub fn f(); example f();");
    ok(PROOF, "lemma l() {} axiom a(); spec fn s() -> int { 1 } use m::x;");
    ok(IMPL, "fn f() {} spec fn s() -> int { 1 } lemma l() {} axiom a(); example f();");
    assert_eq!(errs(SPEC, "lemma l() {}"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
    assert_eq!(errs(SPEC, "axiom a();"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
    assert_eq!(errs(SPEC, "mod m;"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
    assert_eq!(errs(SPEC, "fn f() {}"), [codes::FN_BODY_ROLE]);
    assert_eq!(errs(IMPL, "fn f();"), [codes::FN_BODY_ROLE]);
    assert_eq!(errs(PROOF, "fn f();"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
    assert_eq!(errs(PROOF, "fn f() {}"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
    assert_eq!(errs(PROOF, "struct S {}"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
    assert_eq!(errs(PROOF, "example f();"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
    assert_eq!(errs(PROOF, "const C: u8 = 1;"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
}

#[test]
fn constructs_outside_0_1_are_named() {
    use codes::Unsupported as U;
    // Lifted by 0.2 (ch. 01 §8): the parser accepts them and `profile::constructs_beyond_0_1`
    // names them with the code and message 0.1 refused them with.
    let lifted: &[(&str, U)] = &[
        ("fn f() { let t = (1, 2); }", U::Tuples),
        ("fn f() { let (a, b) = g(); }", U::Tuples),
        ("struct S(u8);", U::Tuples),
        ("fn f(x: (u8, u8)) {}", U::Tuples),
        ("fn f(x: P) { let y = x.0; }", U::Tuples),
        ("fn f() { match x { (a, b) => 1 } }", U::Tuples),
        ("enum E { A(u8) }", U::EnumPayloads),
        ("enum E { A { x: u8 } }", U::EnumPayloads),
        ("fn f() -> Result<u8, u8> { 0 }", U::ResultType),
        ("fn f<T>(x: T) {}", U::Generics),
        ("struct S<T> { x: T }", U::Generics),
        ("fn f(x: Wrapper<u8>) {}", U::Generics),
        ("fn f() { let x = g::<u8>(); }", U::Generics),
        ("trait T {}", U::Traits),
        ("impl S { fn f() {} }", U::Methods),
        ("fn f(self) {}", U::Methods),
        ("fn f(&mut self) {}", U::Methods),
        ("fn f(x: u8) { x.foo(); }", U::Methods),
        ("fn f() { let g = |x| x; }", U::Closures),
        ("fn f(g: fn(u8) -> u8) {}", U::Closures),
        ("fn f() { for i in 0..3 {} }", U::ForLoops),
        ("fn f() { loop {} }", U::LoopLoops),
        ("fn f() { break; }", U::Break),
        ("fn f() { continue; }", U::Continue),
        ("fn f(a: [u8; 2]) { g(&a[0]); }", U::ElementBorrows),
        ("fn f(a: [u8; 2]) { g(&a[0..1]); }", U::ElementBorrows),
        ("fn f(x: Box<u8>) {}", U::HeapAllocation),
        ("fn f(x: Vec<u8>) {}", U::HeapAllocation),
        ("fn f(s: &str) {}", U::StringValues),
        ("fn f() { g(\"x\"); }", U::StringValues),
        ("fn f(x: i128) {}", U::WideIntegers),
        ("fn f() { let x = 1u128; }", U::WideIntegers),
        ("partial fn f() {}", U::PartialFn),
        ("fn f() uses net {}", U::Effect),
    ];
    for (src, u) in lifted {
        let (file, d) = parse_file(FileId(0), IMPL, src);
        assert!(d.is_empty(), "{src}: {}", render(src, &d));
        let beyond = profile::constructs_beyond_0_1(&file);
        let got: Vec<_> = beyond.iter().map(|x| (x.code.as_str(), x.message.as_str())).collect();
        assert_eq!(got.len(), 1, "{src}: {got:?}");
        assert_eq!(got[0].0, u.code(), "{src}: {got:?}");
        if *u != U::Effect {
            assert_eq!(got[0].1, u.message(), "{src}");
        } else {
            assert_eq!(got[0].1, "not supported in 0.1: effect `net`");
        }
        assert!(got[0].1.starts_with("not supported in 0.1: "), "{src}");
    }
    // Still excluded by 0.2: refused by the parser under the 0.1 code, with the 0.2 message.
    let excluded: &[(&str, U)] = &[
        ("fn f(x: impl T) {}", U::Traits),
        ("fn f(x: u8) { let r = &x; }", U::LocalReferences),
        ("fn f(x: u8) { let r: &u8 = g(); }", U::LocalReferences),
        ("fn f() -> &u8 {}", U::StoredReferences),
        ("struct S { r: &u8 }", U::StoredReferences),
        ("type R = &u8;", U::StoredReferences),
        ("fn f(x: &&u8) {}", U::StoredReferences),
        ("fn f(x: Option<&u8>) {}", U::StoredReferences),
        ("fn f(x: &[&u8]) {}", U::StoredReferences),
        ("fn f() { let s = \"x\"; }", U::StringValues),
        ("fn f() { let x = 1.5; }", U::FloatingPoint),
        ("fn f(x: f64) {}", U::FloatingPoint),
        ("fn f() { let x = 2f32; }", U::FloatingPoint),
        ("fn f(x: isize) {}", U::WideIntegers),
        ("trusted fn f() {}", U::TrustedFn),
        ("extern fn f();", U::ExternFn),
        ("fn f(p: *const u8) {}", U::RawPointers),
        ("fn f() { println!(\"x\"); }", U::Macros),
        ("macro_rules! m { () => {} }", U::Macros),
        ("mod m { fn f() {} }", U::NestedModules),
        ("fn f() { let x = a::b::c; }", U::NestedModules),
        ("use a::b::c;", U::NestedModules),
        ("fn ƒ() {}", U::UnicodeIdentifiers),
        ("fn f(c: char) {}", U::CharType),
        ("fn f() { let c = 'a'; }", U::CharType),
        ("fn f(x: &'a u8) {}", U::Lifetimes),
        ("fn f() uses ffi {}", U::Effect),
        ("pub use a::b;", U::ReExports),
        ("fn f(x: &dyn T) {}", U::DynTrait),
        ("async fn f() {}", U::AsyncAwait),
        ("trait T { type Item; }", U::AssociatedItems),
        ("impl Drop for S {}", U::DropImpls),
        ("fn f() { 'a: { } }", U::NonLoopLabels),
    ];
    for (src, u) in excluded {
        let (_, d) = parse_file(FileId(0), IMPL, src);
        let got: Vec<_> = d.iter().map(|x| (x.code.as_str(), x.message.as_str())).collect();
        assert_eq!(got.len(), 1, "{src}: {got:?}");
        assert_eq!(got[0].0, u.code(), "{src}: {got:?}");
        if *u != U::Effect {
            assert_eq!(got[0].1, profile::refusal(*u), "{src}");
        } else {
            assert_eq!(got[0].1, "not supported in 0.2: effect `ffi`");
        }
    }
    assert_eq!(profile::refusal(U::WideIntegers), "not supported in 0.2: `isize`");
    assert_eq!(profile::refusal(U::Traits), "not supported in 0.2: `impl Trait` types");
    assert_eq!(profile::refusal(U::Lifetimes), "not supported in 0.2: lifetimes");
}

#[test]
fn unsupported_items_do_not_cascade() {
    // An excluded item is skipped as a whole; the next item parses.
    let src = "async fn s() {\n    f();\n}\nfn g() {}\nextern fn h() { k(); }\nfn k() {}\n";
    let (f, d) = parse_file(FileId(0), IMPL, src);
    let codes: Vec<_> = d.iter().map(|x| x.code.as_str()).collect();
    assert_eq!(codes, ["E0231", "E0221"]);
    let names: Vec<_> = f.items.iter().map(|i| i.kind.name().unwrap().name.as_str()).collect();
    assert_eq!(names, ["g", "k"]);
}

#[test]
fn recovery_reports_independent_errors() {
    let src = "fn a() { let x = ; let y = 1; }\nfn b() -> u8 { 1 + }\nstruct C { x: }\n\
               fn d() { f() g(); let y = 1 }\nfn fine() {}\n";
    let (f, d) = parse_file(FileId(0), IMPL, src);
    let codes: Vec<_> = d.iter().map(|x| x.code.as_str()).collect();
    assert_eq!(codes, ["E0100", "E0100", "E0100", "E0100", "E0100"], "{}", render(src, &d));
    let names: Vec<_> = f.items.iter().map(|i| i.kind.name().unwrap().name.as_str()).collect();
    assert_eq!(names, ["a", "b", "d", "fine"]);
    // Statement-level recovery keeps the statements after the error.
    let ItemKind::Fn(a) = &f.items[0].kind else { panic!() };
    assert_eq!(a.body.as_ref().unwrap().stmts.len(), 1);
    // Diagnostics are sorted by position.
    let los: Vec<_> = d.iter().map(|x| x.span.lo).collect();
    let mut sorted = los.clone();
    sorted.sort();
    assert_eq!(los, sorted);
}

#[test]
fn lexical_errors_surface_through_parse_file() {
    assert_eq!(errs(IMPL, "\u{FEFF}fn f() {}"), [codes::BYTE_ORDER_MARK]);
    assert_eq!(errs(IMPL, "fn f() {}\r"), [codes::BARE_CR]);
    assert_eq!(errs(IMPL, "fn f() {}\0"), [codes::NUL_BYTE]);
    assert_eq!(errs(IMPL, "fn f() { /* open"), [codes::UNTERMINATED_BLOCK_COMMENT, codes::UNEXPECTED_TOKEN]);
    assert_eq!(errs(IMPL, "fn f() { print_str(\"\\q\"); }"), [codes::MALFORMED_ESCAPE]);
    assert_eq!(errs(IMPL, "fn f() { let x = 0b102; }"), [codes::MALFORMED_INT]);
    assert_eq!(errs(IMPL, "fn f() { let x = 1 $ 2; }"), [codes::UNEXPECTED_CHAR]);
    assert!(errs(IMPL, "fn f() {}\r\n// ok\r\n").is_empty());
    assert!(decode_source(FileId(0), b"fn f() {}").is_ok());
    let d = decode_source(FileId(2), b"fn \xFF() {}").unwrap_err();
    assert_eq!(d.code, codes::INVALID_UTF8);
    assert_eq!((d.span.file, d.span.lo, d.span.hi), (FileId(2), 3, 4));
}

#[test]
fn doc_comments_attach_to_the_next_item() {
    let src = "/// One.\n/// Two.  \nfn f() {}\n\n/// Dangling.\n// plain\nfn g() {}\n#[test]\n/// After attr.\nfn h() {}\n\
               fn i() {\n    /// not an item\n    let x = 1;\n}\n";
    let (f, d) = parse_file(FileId(0), IMPL, src);
    assert!(d.is_empty());
    let docs: Vec<Option<Vec<String>>> = f.items.iter().map(|i| i.doc.as_ref().map(|d| d.lines.clone())).collect();
    assert_eq!(
        docs,
        vec![
            Some(vec![" One.".to_string(), " Two.".to_string()]),
            None,
            Some(vec![" After attr.".to_string()]),
            None
        ]
    );
    let doc = f.items[0].doc.as_ref().unwrap();
    assert_eq!(&src[doc.span.lo as usize..doc.span.hi as usize], "/// One.\n/// Two.  ");
}

#[test]
fn spans_are_exact() {
    let src = "fn f() { let x = a + b; }";
    let (f, d) = parse_file(FileId(3), IMPL, src);
    assert!(d.is_empty());
    let it = &f.items[0];
    assert_eq!((it.span.file, it.span.lo, it.span.hi), (FileId(3), 0, src.len() as u32));
    let ItemKind::Fn(func) = &it.kind else { panic!() };
    let body = func.body.as_ref().unwrap();
    assert_eq!(&src[body.span.lo as usize..body.span.hi as usize], "{ let x = a + b; }");
    let s = &body.stmts[0];
    assert_eq!(&src[s.span.lo as usize..s.span.hi as usize], "let x = a + b;");
    let StmtKind::Let(l) = &s.kind else { panic!() };
    assert_eq!(&src[l.init.span.lo as usize..l.init.span.hi as usize], "a + b");
    let ExprKind::Binary { op_span, .. } = &l.init.kind else { panic!() };
    assert_eq!(&src[op_span.lo as usize..op_span.hi as usize], "+");
    let printed = debug::print_file(&f, true);
    assert!(printed.contains("(+@17..22 a@17..18 b@21..22)"), "{printed}");
    // Split `>>` tokens give exact spans to both type arguments.
    let src = "spec fn f(s: Seq<Seq<int>>) -> int { 0 }";
    let (f, _) = parse_file(FileId(0), SPEC, src);
    let ItemKind::SpecFn(sf) = &f.items[0].kind else { panic!() };
    let ty = &sf.params[0].ty;
    assert_eq!(&src[ty.span.lo as usize..ty.span.hi as usize], "Seq<Seq<int>>");
}

#[test]
fn parsing_is_deterministic() {
    for (name, src) in CORPUS {
        let (role, _) = FileRole::from_path(name).unwrap();
        let a = parse_file(FileId(0), role, src);
        let b = parse_file(FileId(0), role, src);
        assert_eq!(a.0, b.0);
        assert_eq!(debug::print_file(&a.0, true), debug::print_file(&b.0, true));
    }
}

#[test]
fn deep_nesting_is_refused_without_crashing() {
    let deep = |open: &str, mid: &str, close: &str, n: usize| format!("{}{}{}", open.repeat(n), mid, close.repeat(n));
    let cases = [
        format!("fn f() {{ let x = {}; }}", deep("(", "1", ")", 5000)),
        format!("fn f() {{ let x = {}1; }}", "- ".repeat(5000)),
        format!("fn f() {{ let x = 1{}; }}", " + 1".repeat(100_000)),
        format!("fn f() {{ let x = a{}; }}", ".b".repeat(5000)),
        format!("fn f() {{ let x = a{}; }}", " as u8".repeat(5000)),
        format!("fn f() {}", deep("{ ", "", " }", 5000)),
        format!("fn f(x: {}) {{}}", deep("Option<", "u8", ">", 5000)),
        format!("spec fn f() -> bool {{ {} }}", "true ==> ".repeat(5000) + "true"),
        format!("fn f() {{ {} }}", "if c { 1 } else ".repeat(5000) + "{ 2 }"),
    ];
    for src in &cases {
        let (_, d) = parse_file(FileId(0), IMPL, src);
        let codes: Vec<_> = d.iter().map(|x| x.code.as_str()).collect();
        assert!(codes.contains(&codes::TOO_DEEP), "{}…: {codes:?}", &src[..40]);
        assert!(codes.len() <= 3, "{}…: {codes:?}", &src[..40]);
    }
    // The limit (64 levels; a block with a tail counts two) is far above real programs; 30
    // levels of every shape are accepted and formatted within the 2 MiB stack of a test thread.
    let n = 30;
    let accepted = [
        format!("fn f() -> u8 {{ {} }}", deep("(", "1", ")", n)),
        format!("fn f() -> u8 {{ {} }}", deep("(1 + ", "1", ")", n)),
        format!("fn f() -> u8 {}", deep("{ ", "1", " }", n)),
        format!("fn f() -> u8 {}", deep("{ if c ", "{ 1 }", " else { 2 } }", n)),
        format!("fn f() -> u8 {{ {} }}", deep("g(", "1", ")", n)),
        format!("fn f(x: {}) {{}}", deep("Option<", "u8", ">", n)),
        format!("fn f() {{ {} }}", "if c { 1 } else ".repeat(n) + "{ 2 }"),
        format!("lemma l() {}", deep("{ assert true by ", "{}", "; }", n)),
    ];
    for src in &accepted {
        let role = if src.starts_with("lemma") { PROOF } else { IMPL };
        ok(role, src);
        let once = makoto_syntax::format(src).unwrap();
        assert_eq!(makoto_syntax::format(&once).unwrap(), once);
    }
}
