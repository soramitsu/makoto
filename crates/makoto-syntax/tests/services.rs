//! The 0.2 services profile syntax (ch. 01 §8.1–§8.2): every new production is accepted,
//! formats to text that parses to the same tree and formats to itself; the exclusions are
//! refused with their codes; the hard spots of the grammar are pinned down; and
//! `profile::constructs_beyond_0_1` names every construct a 0.1 checker cannot take.

mod common;

use common::*;
use makoto_base::FileId;
use makoto_syntax::codes::{self, Unsupported};
use makoto_syntax::{debug, format, format_file, parse_file, profile, FileRole};

const IMPL: FileRole = FileRole::Impl;
const SPEC: FileRole = FileRole::Spec;
const PROOF: FileRole = FileRole::Proof;

/// Parse without diagnostics; format; the formatted text parses without diagnostics to the
/// same tree and formats to itself. Returns the compact S-expression of the tree.
fn accept(role: FileRole, src: &str) -> String {
    let (f, d) = parse_file(FileId(0), role, src);
    assert!(d.is_empty(), "unexpected diagnostics for {src:?}:\n{}", render(src, &d));
    let tree = debug::file_sexp(&f, false).compact();
    let out = format_file(FileId(0), src).unwrap_or_else(|d| panic!("format failed for {src:?}:\n{}", render(src, &d)));
    let (g, d) = parse_file(FileId(0), role, &out);
    assert!(d.is_empty(), "formatted text has diagnostics:\n{out}\n{}", render(&out, &d));
    assert_eq!(debug::file_sexp(&g, false).compact(), tree, "{src:?} formatted to\n{out}");
    assert_eq!(format(&out).unwrap(), out, "not idempotent:\n{out}");
    tree
}

/// `accept` for the body of `fn t() { … }`; returns the first statement.
fn accept_stmt(src: &str) -> String {
    accept(IMPL, &format!("fn t() {{ {src} }}"));
    exec_stmt(src)
}

/// `accept` for the initializer of `let v = …;`.
fn accept_expr(src: &str) -> String {
    accept(IMPL, &format!("fn t() {{ let v = {src}; }}"));
    exec_expr(src)
}

/// The codes and messages of the diagnostics of a file.
fn diagnostics(role: FileRole, src: &str) -> Vec<(String, String)> {
    let (_, d) = parse_file(FileId(0), role, src);
    d.iter().map(|x| (x.code.clone(), x.message.clone())).collect()
}

/// The codes of a file that 0.2 parses but 0.1 did not have, by `constructs_beyond_0_1`.
fn beyond_0_1(role: FileRole, src: &str) -> Vec<String> {
    let (f, d) = parse_file(FileId(0), role, src);
    assert!(d.is_empty(), "unexpected diagnostics for {src:?}:\n{}", render(src, &d));
    profile::constructs_beyond_0_1(&f).into_iter().map(|x| x.code).collect()
}

fn code(u: Unsupported) -> String {
    u.code().to_string()
}

// ---- items ---------------------------------------------------------------------------------

#[test]
fn generic_and_partial_functions() {
    assert_eq!(
        accept(IMPL, "partial fn spin(n: u8) -> u8 { n }"),
        "(file impl (item (fn spin partial (params (param n u8)) (ret u8) (body (block (tail n))))))"
    );
    assert_eq!(
        accept(IMPL, "fn pick<T: Ord + Clone, const N: usize,>(a: [T; N]) -> T { a[0] }"),
        "(file impl (item (fn pick (generics (T (bounds Ord Clone)) (const N)) (params (param a (array T N))) (ret T) (body (block (tail (index a 0)))))))"
    );
    assert_eq!(
        accept(IMPL, "fn apply<F: FnMut(&u8) -> u8, G: Fn(), H: FnOnce(u8, u16)>(f: F) {}"),
        "(file impl (item (fn apply (generics (F (bounds (FnMut (params (ref u8)) (ret u8)))) (G (bounds (Fn (params)))) (H (bounds (FnOnce (params u8 u16))))) (params (param f F)) (body (block)))))"
    );
    assert_eq!(
        accept(IMPL, "fn f<T: Into<Vec<u8>>>(x: T) {}"),
        "(file impl (item (fn f (generics (T (bounds (inst Into (args (inst Vec (args u8))))))) (params (param x T)) (body (block)))))"
    );
    accept(SPEC, "spec fn size<T>(s: Seq<T>) -> nat { s.len() }");
    accept(PROOF, "lemma keep<T>(s: Seq<T>) ensures s.len() >= 0 {}");
    accept(PROOF, "axiom total<K>(k: K) ensures true;");
}

#[test]
fn structs_enums_and_aliases() {
    assert_eq!(
        accept(IMPL, "struct Pair<A, B>(A, B);"),
        "(file impl (item (struct Pair (generics (A) (B)) (tuple-struct A B))))"
    );
    assert_eq!(
        accept(IMPL, "struct Span { lo: u32, hi: u32 } invariant |s| s.lo <= s.hi\nfn next() {}"),
        "(file impl (item (struct Span (field lo u32) (field hi u32) (invariant s (spec (<= (. s lo) (. s hi)))))) (item (fn next (params) (body (block)))))"
    );
    assert_eq!(
        accept(IMPL, "enum Shape<T> { Dot, Line(T, T,), Box { w: T, h: T } }"),
        "(file impl (item (enum Shape (generics (T)) Dot (Line T T) (Box (field w T) (field h T)))))"
    );
    assert_eq!(
        accept(IMPL, "type Step = fn(x: u8) -> u8 requires x < 255 ensures result == x + 1;"),
        "(file impl (item (type Step (fn-type (x u8) (ret u8)) (clauses (requires (spec (< x 255))) (ensures (spec (== result (+ x 1))))))))"
    );
    assert_eq!(
        accept(IMPL, "type Retry<E> = partial fn(u8, &[u8]) -> Result<u8, E>;"),
        "(file impl (item (type Retry (generics (E)) (fn-type partial u8 (slice u8) (ret (inst Result (args u8 E)))))))"
    );
    assert_eq!(
        accept(IMPL, "#[derive(Copy, Clone, Eq)] #[linear] struct Token { id: u128 }"),
        "(file impl (item (attr derive Copy Clone Eq) (attr linear) (struct Token (field id u128))))"
    );
    accept(IMPL, "#[derive(Clone)] #[derive(Eq)] enum E { A(i128) }");
    accept(IMPL, "const GREETING: str = \"hi\";");
}

#[test]
fn traits_and_impls() {
    let src = "trait Ledger<T>: Eq + Clone {
        fn total(&self) -> u64;
        partial fn wait(&mut self) {}
        spec fn view(self) -> Seq<T>;
        lemma stable(self) ensures self.view() == self.view();
    }
    impl<T: Clone> Ledger<T> for Book<T> {
        #[inline(always)]
        pub fn total(&self) -> u64 { self.sum }
        fn wait(&mut self) {}
        spec fn view(self) -> Seq<T> { self.items@ }
        lemma stable(self) {}
    }
    impl Book<u8> { fn new() -> Self { Self { sum: 0, items: Vec::new() } } fn take(self) -> u64 { self.sum } }";
    let tree = accept(IMPL, src);
    assert!(tree.starts_with("(file impl (item (trait Ledger (generics (T)) (bounds Eq Clone) (item (fn total (self &) (params) (ret u64)))"), "{tree}");
    assert!(tree.contains("(item (impl (generics (T (bounds Clone))) (for (inst Ledger (args T))) (inst Book (args T)) (item (attr inline always) pub (fn total (self &)"), "{tree}");
    assert!(tree.contains("(fn new (params) (ret Self) (body (block (tail (struct-lit Self (sum 0) (items (call Vec::new)))))))) (item (fn take (self value)"), "{tree}");
    // Trait members carry neither attributes nor `pub`; associated items are refused.
    assert_eq!(errs(IMPL, "trait T { pub fn f(); }"), [codes::MODIFIER_NOT_ALLOWED]);
    assert_eq!(errs(IMPL, "trait T { #[test] fn f(); }"), [codes::MODIFIER_NOT_ALLOWED]);
    assert_eq!(errs(IMPL, "trait T { type Item; fn f(); }"), [code(Unsupported::AssociatedItems)]);
    assert_eq!(errs(IMPL, "impl S { const C: u8 = 1; }"), [code(Unsupported::AssociatedItems)]);
    assert_eq!(errs(IMPL, "fn f() -> Self::Item {}"), [code(Unsupported::AssociatedItems)]);
    assert_eq!(errs(IMPL, "impl Drop for S { fn drop(&mut self) {} }"), [code(Unsupported::DropImpls)]);
    // The grammar admits a receiver on any function (the front end requires an impl or
    // trait); bodies may be omitted only in a trait or impl, and a spec fn's also in a .spec.mkt
    // file (an uninterpreted spec function).
    assert_eq!(accept(IMPL, "fn f(&self) -> u8 { self.x }"), "(file impl (item (fn f (self &) (params) (ret u8) (body (block (tail (. self x)))))))");
    assert_eq!(errs(PROOF, "axiom a(self);"), [codes::MISPLACED_SELF]);
    assert_eq!(errs(IMPL, "fn f() -> u8 { self.x }"), [codes::MISPLACED_SELF]);
    accept(SPEC, "spec fn f() -> bool;");
    assert_eq!(errs(IMPL, "lemma l() ensures true;"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(errs(IMPL, "impl S { fn f(self: Self) {} }"), [codes::UNEXPECTED_TOKEN]);
    // An interface can seal an inherent method, but cannot define its body or implement a trait.
    accept(SPEC, "pub trait Show { fn show(&self) -> u8; }");
    accept(SPEC, "impl S { pub fn code(&self) -> u8 ensures result > 0; }");
    assert_eq!(errs(SPEC, "impl S { pub fn code(&self) -> u8 { 1 } }"), [codes::FN_BODY_ROLE]);
    assert_eq!(errs(SPEC, "impl S { fn a(); fn b() {} }"), [codes::FN_BODY_ROLE]);
    assert_eq!(errs(IMPL, "impl S { fn a(); }"), [codes::FN_BODY_ROLE]);
    assert_eq!(errs(SPEC, "impl Show for S { fn a(); }"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
    assert_eq!(errs(SPEC, "impl S { spec fn a() -> bool; }"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
    accept(SPEC, "impl S { pub spec fn view(&self) -> u8 { self.x } pub fn read(&self) -> u8; }");
    for role in [IMPL, SPEC] {
        assert_eq!(errs(role, "impl S { spec fn view(&self) -> bool; }"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
        assert_eq!(errs(role, "impl S { spec fn ignored(&self) -> bool { true } }"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
    }
    assert_eq!(errs(SPEC, "impl S { lemma law() {} }"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
    assert_eq!(errs(SPEC, "impl S {}"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
    assert_eq!(errs(PROOF, "trait T {}"), [codes::ITEM_NOT_ALLOWED_IN_ROLE]);
}

// ---- types ---------------------------------------------------------------------------------

#[test]
fn types() {
    assert_eq!(
        accept(IMPL, "fn f(t: (u8, (bool, i128),), g: fn(u8) -> u8, h: &Vec<Option<u128>>) -> HashMap<u8, Vec<u8>> {}"),
        "(file impl (item (fn f (params (param t (tuple u8 (tuple bool i128))) (param g (fn-type u8 (ret u8))) (param h (ref (inst Vec (args (Option u128)))))) (ret (inst HashMap (args u8 (inst Vec (args u8))))) (body (block)))))"
    );
    // Constant generic arguments: a literal, a negated literal or a block.
    assert_eq!(
        accept(IMPL, "fn f(a: Buf<8, -1, { N + 1 }>) {}"),
        "(file impl (item (fn f (params (param a (inst Buf (args (const 8) (const (neg 1)) (const (block (tail (+ N 1)))))))) (body (block)))))"
    );
    // One-element tuples do not exist (ch. 01 §8.3: two or more elements).
    assert_eq!(errs(IMPL, "fn f(t: (u8,)) {}"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(errs(IMPL, "fn f(t: (u8)) {}"), [codes::UNEXPECTED_TOKEN]);
    // References in function types and closure bounds are parameters, not stored references.
    accept(IMPL, "type Visit = fn(&mut [u8], &str);");
    assert_eq!(errs(IMPL, "type T = fn() -> &u8;"), [code(Unsupported::StoredReferences)]);
}

#[test]
fn contracted_function_types_only_in_aliases() {
    // The clauses after a function type in a signature belong to the function.
    assert_eq!(
        accept(IMPL, "fn make() -> fn(u8) -> u8 requires true {}"),
        "(file impl (item (fn make (params) (ret (fn-type u8 (ret u8))) (clauses (requires (spec true))) (body (block)))))"
    );
    assert_eq!(errs(IMPL, "fn f(g: fn(u8) -> u8 requires true) {}"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(errs(IMPL, "struct S { g: fn(u8) requires true }"), [codes::UNEXPECTED_TOKEN]);
    // An alias of a non-function type takes `where`, not clauses.
    assert_eq!(errs(IMPL, "type T = u8 requires true;"), [codes::UNEXPECTED_TOKEN]);
    // The grammar's first `TypeAlias` form admits `where` after any type, function types
    // included; whether such a refinement means anything is the front end's question.
    accept(IMPL, "type F = fn(u8) where true;");
}

// ---- statements ----------------------------------------------------------------------------

#[test]
fn loops_labels_break_and_continue() {
    assert_eq!(
        accept_stmt("'outer: loop invariant ok { break 'outer; }"),
        "(loop (label 'outer) (clauses (invariant (spec ok))) (block (break 'outer)))"
    );
    assert_eq!(
        accept_stmt("for i in 0..n invariant i <= n decreases n - i { continue; }"),
        "(for i (.. 0 n) (clauses (invariant (spec (<= i n))) (decreases (spec (- n i)))) (block (continue)))"
    );
    assert_eq!(accept_stmt("for (i, x) in v.iter().enumerate() {}"), "(for (tuple-pat i x) (method (method v iter) enumerate) (block))");
    assert_eq!(accept_stmt("for _ in 1..=3 {}"), "(for _ (..= 1 3) (block))");
    assert_eq!(accept_stmt("for x in &mut v[1..] {}"), "(for x (&mut (subslice v (lo 1))) (block))");
    assert_eq!(accept_stmt("for x in &self_.items {}"), "(for x (& (. self_ items)) (block))");
    assert_eq!(
        accept_stmt("#[unroll] 'scan: while i < n { continue 'scan; }"),
        "(unroll-while (label 'scan) (< i n) (block (continue 'scan)))"
    );
    assert_eq!(accept_stmt("while let Some(x) = q.pop() { f(x); }"), "(while (let (Some x)) (method q pop) (block (expr (call f x))))");
}

#[test]
fn let_patterns_and_let_else() {
    assert_eq!(accept_stmt("let (a, mut b) = pair;"), "(let-pat (tuple-pat a (mut b)) pair)");
    assert_eq!(accept_stmt("let Point { x, y: _ } = p;"), "(let-pat (struct-pat Point (x) (y _)) p)");
    assert_eq!(
        accept_stmt("let Some(v): Option<u8> = o else { return; };"),
        "(let-pat (Some v) (: (Option u8)) o (else (block (return))))"
    );
    assert_eq!(accept_stmt("let x = f()? else { return; };"), "(let-pat x (? (call f)) (else (block (return))))");
    // A plain binding is still the 0.1 `let`.
    assert_eq!(accept_stmt("let mut x: u8 = 1;"), "(let-mut x (: u8) 1)");
}

#[test]
fn labels_against_lifetimes() {
    assert_eq!(errs(IMPL, "fn f<'a>(x: &'a u8) {}"), [code(Unsupported::Lifetimes), code(Unsupported::Lifetimes)]);
    assert_eq!(exec_errs("x = 'a;"), [code(Unsupported::Lifetimes)]);
    assert_eq!(exec_errs("let c = 'x';"), [code(Unsupported::CharType)]);
    // A label before anything but a loop is refused; the statement after it is kept.
    let (f, d) = parse_file(FileId(0), IMPL, "fn f() { 'a: { g(); } h(); }");
    assert_eq!(d.iter().map(|x| x.code.clone()).collect::<Vec<_>>(), [code(Unsupported::NonLoopLabels)]);
    assert_eq!(
        debug::file_sexp(&f, false).compact(),
        "(file impl (item (fn f (params) (body (block (expr-nosemi (block (expr (call g)))) (expr (call h)))))))"
    );
    // `break` and `continue` are statements.
    assert_eq!(exec_errs("let x = break;"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(exec_errs("loop {} 'b"), [code(Unsupported::Lifetimes)]);
}

// ---- expressions ---------------------------------------------------------------------------

#[test]
fn closures_against_or_and_quantifier_binders() {
    assert_eq!(accept_expr("x || y"), "(|| x y)");
    assert_eq!(accept_expr("|| 1"), "(closure (params) 1)");
    assert_eq!(accept_expr("| | 1"), "(closure (params) 1)");
    assert_eq!(accept_expr("f(|| 1, a || b)"), "(call f (closure (params) 1) (|| a b))");
    assert_eq!(accept_expr("|x| x | y"), "(closure (params (x)) (| x y))");
    assert_eq!(accept_expr("move |a: u8, b: &u8| a + *b"), "(closure move (params (a u8) (b (ref u8))) (+ a (deref b)))");
    assert_eq!(
        accept_expr("|x: u8| -> u8 requires x < 9 { x + 1 }"),
        "(closure (params (x u8)) (ret u8) (clauses (requires (spec (< x 9)))) (block (tail (+ x 1))))"
    );
    assert_eq!(accept_expr("v.iter().map(|x| x * 2)"), "(method (method v iter) map (closure (params (x)) (* x 2)))");
    // In a specification, `|` after `forall`/`exists` opens binders, and a closure is refused.
    assert_eq!(spec_expr("forall |i: int| i > 0 || i <= 0"), "(forall (binders (i int)) (|| (> i 0) (<= i 0)))");
    assert_eq!(spec_expr("exists |i in 0..n| a[i] == 0"), "(exists (binders (i in 0 n)) (== (index a i) 0))");
    assert_eq!(spec_errs("all(|x| x > 0)"), [codes::EXEC_ONLY_IN_SPEC]);
    // A closure in a binder's upper endpoint needs parentheses.
    assert_eq!(spec_errs("exists |i in 0..|| 1| true"), [codes::UNEXPECTED_TOKEN]);
    // Closure parameters take no trailing comma; the body of an untyped closure is an
    // expression, so a block body needs `-> T`.
    assert_eq!(exec_errs("let f = |a, | a;"), [codes::UNEXPECTED_TOKEN]);
}

#[test]
fn generic_arguments_against_comparisons_and_shifts() {
    assert_eq!(accept_expr("a < b && c > d"), "(&& (< a b) (> c d))");
    assert_eq!(accept_expr("f(a < b, c > (d))"), "(call f (< a b) (> c (paren d)))");
    assert_eq!(accept_expr("x << 2 >> 1"), "(>> (<< x 2) 1)");
    assert_eq!(accept_expr("parse::<u64>(s)"), "(call parse (args u64) s)");
    // Paths have at most two segments, so type arguments come after the whole path.
    assert_eq!(exec_errs("let v = Vec::<u8>::new();"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(accept_expr("v.collect::<Vec<u8>>()"), "(method v collect (args (inst Vec (args u8))))");
    assert_eq!(accept_expr("s.parse::<u8>()? + 1"), "(+ (? (method s parse (args u8))) 1)");
    assert_eq!(accept_stmt("let v: Vec<Vec<u8>>= w;"), "(let v (: (inst Vec (args (inst Vec (args u8))))) w)");
    assert_eq!(accept_stmt("let v: Option<Vec<u8>>=w;"), "(let v (: (Option (inst Vec (args u8)))) w)");
    // A turbofish is followed by the call.
    assert_eq!(exec_errs("let v = f::<u8>;"), [codes::UNEXPECTED_TOKEN]);
}

#[test]
fn postfix_tuple_and_struct_expressions() {
    assert_eq!(accept_expr("t.0.1 + (a, b,).1"), "(+ (tuple-field (tuple-field t 0) 1) (tuple-field (tuple a b) 1))");
    assert_eq!(accept_expr("Point { x: 1, ..*base }"), "(struct-lit Point (x 1) (.. (deref base)))");
    assert_eq!(accept_expr("Point { ..p }"), "(struct-lit Point (.. p))");
    assert_eq!(accept_expr("Self::new(1)"), "(call Self::new 1)");
    assert_eq!(accept_expr("v.len() + w.push(1)"), "(+ (len v) (method w push 1))");
    assert_eq!(accept_expr("f(\"text\", b\"raw\")"), "(call f \"text\" b\"raw\")");
    assert_eq!(accept_expr("if let Some(x) = o { x } else { 0 }"), "(if (let (Some x)) o (block (tail x)) (else (block (tail 0))))");
    assert_eq!(accept_stmt("*cell = 1;"), "(= (deref cell) 1)");
    assert_eq!(accept_stmt("p.0 += 1;"), "(+= (tuple-field p 0) 1)");
    // Tuple fields are canonical decimal indices; one-element tuples do not exist.
    assert_eq!(exec_errs("let x = t.01;"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(exec_errs("let x = t.0u8;"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(exec_errs("let x = (a,);"), [codes::UNEXPECTED_TOKEN]);
    // A string literal is a whole argument or a whole constant, nothing else.
    assert_eq!(exec_errs("let s = \"x\";"), [code(Unsupported::StringValues)]);
    // `?` and views have their modes.
    assert_eq!(spec_errs("f(x)? == 1"), [codes::EXEC_ONLY_IN_SPEC]);
    assert_eq!(exec_errs("let n = v@;"), [codes::SPEC_ONLY_IN_EXEC]);
    assert_eq!(spec_expr("v@.len() == s@[0]"), "(== (len (@ v)) (index (@ s) 0))");
}

#[test]
fn subslices_only_under_a_borrow() {
    assert_eq!(accept_expr("f(&a[1..], &mut b.c[..n], &d[i..j])"), "(call f (& (subslice a (lo 1))) (&mut (subslice (. b c) (hi n))) (& (subslice d (lo i) (hi j))))");
    assert_eq!(accept_expr("f(&a[i].x, &(*p).y)"), "(call f (& (. (index a i) x)) (& (. (paren (deref p)) y)))");
    assert_eq!(exec_errs("let s = a[1..2];"), [codes::MISPLACED_BORROW]);
    assert_eq!(exec_errs("f(&g(a[1..2]));"), [codes::NOT_A_PLACE, codes::MISPLACED_BORROW]);
    assert_eq!(exec_errs("f(&a[1..][0]);"), [codes::NOT_A_PLACE]);
}

#[test]
fn struct_literals_in_undelimited_positions() {
    // As in 0.1 (D-21): no struct literal in the undelimited head of a loop or condition.
    assert_eq!(accept_stmt("for x in (S { a: 1 }).items {}"), "(for x (. (paren (struct-lit S (a 1))) items) (block))");
    assert!(!exec_errs("for x in S { a: 1 } {}").is_empty());
    assert!(!exec_errs("while let Some(x) = S { a: 1 } {}").is_empty());
    assert_eq!(accept_stmt("for x in 0..S::MAX {}"), "(for x (.. 0 S::MAX) (block))");
    assert_eq!(accept_stmt("if let P { a } = p {}"), "(tail (if (let (struct-pat P (a))) p (block)))");
    // Closures may stand in the head; their expression bodies stop before `{`.
    assert_eq!(accept_stmt("while all(|x| x > 0) {}"), "(while (call all (closure (params (x)) (> x 0))) (block))");
}

#[test]
fn boundaries_of_type_arguments_closures_and_dereferences() {
    // A cast is followed by a comparison, never by type arguments.
    assert_eq!(accept_expr("x as u8 < y"), "(< (as x u8) y)");
    assert_eq!(accept_expr("x as Wide < y"), "(< (as x Wide) y)");
    // After a turbofish call `>` and `>>` are operators again.
    assert_eq!(
        accept_expr("f::<u8>(x) > g::<Vec<u8>>(y) >> 1"),
        "(> (call f (args u8) x) (>> (call g (args (inst Vec (args u8))) y) 1))"
    );
    assert_eq!(accept_stmt("while v.get::<u8>(i) < n {}"), "(while (< (method v get (args u8) i) n) (block))");
    // Type arguments close before a clause keyword, `=`, `>=` and `{`.
    accept(IMPL, "fn f(v: &mut Vec<Vec<u8>>) -> Result<Vec<u8>, E> requires v.len() > 0 {}");
    accept(IMPL, "const NONE: Option<Wrap<u8>>= None;");
    accept(IMPL, "impl<T: Ord> Ord for Vec<T> {}");
    // Closure bodies: a block, another closure, `||` inside the body.
    assert_eq!(
        accept_expr("spawn(move || { work(); })"),
        "(call spawn (closure move (params) (block (expr (call work)))))"
    );
    assert_eq!(accept_expr("|x| |y| x + y"), "(closure (params (x)) (closure (params (y)) (+ x y)))");
    assert_eq!(accept_expr("|x| x || y"), "(closure (params (x)) (|| x y))");
    assert_eq!(accept_expr("a | b || c"), "(|| (| a b) c)");
    assert_eq!(
        accept_expr("m.with_lock(|v: &mut Counters| { v.n += 1; })"),
        "(method m with_lock (closure (params (v (ref-mut Counters))) (block (+= (. v n) 1))))"
    );
    // A context-neutral argument takes a quantifier and then a closure.
    assert_eq!(
        accept_expr("f(forall |i: int| i > 0, |x| x)"),
        "(call f (forall (binders (i int)) (> i 0)) (closure (params (x)) x))"
    );
    // Dereferences: places, borrows of payloads, and the statement rule of ch. 01 §2.3 (a
    // block-like statement continues through an infix `*`, so it needs its `;` before `*p`).
    assert_eq!(accept_stmt("*b = *b + 1;"), "(= (deref b) (+ (deref b) 1))");
    assert_eq!(accept_expr("f(&*s, &mut *b, a * *c)"), "(call f (& (deref s)) (&mut (deref b)) (* a (deref c)))");
    assert_eq!(exec_errs("if c { } *p = 1;"), [codes::NOT_A_PLACE]);
    accept(IMPL, "fn t() { if c { }; *p = 1; }");
    // Only the carried library can qualify a module name (ch. 05 §11.4).
    assert_eq!(accept_expr("std::task::spawn(f)"), "(call std::task::spawn f)");
    assert_eq!(exec_errs("app::task::spawn(f);"), [code(Unsupported::NestedModules)]);
    assert_eq!(accept_expr("E::V { x: a, y: b }"), "(struct-lit E::V (x a) (y b))");
}

#[test]
fn the_examples_of_the_specification_parse() {
    // ch. 02 §11.3, with one `ensures` per conjunct: the comma form of the chapter's example is
    // not in the grammar of ch. 01 §8.2.
    let ord = "trait Ord: Eq {
        spec fn le(a: Self, b: Self) -> bool;
        fn cmp(&self, other: &Self) -> Ordering
            ensures (result == Ordering::Less) == (Self::le(*self, *other) && *self != *other)
            ensures (result == Ordering::Equal) == (*self == *other);
        lemma le_refl(a: Self) ensures Self::le(a, a);
        lemma le_antisym(a: Self, b: Self) requires Self::le(a, b) && Self::le(b, a) ensures a == b;
        lemma le_trans(a: Self, b: Self, c: Self) requires Self::le(a, b) && Self::le(b, c) ensures Self::le(a, c);
        lemma le_total(a: Self, b: Self) ensures Self::le(a, b) || Self::le(b, a);
    }";
    accept(IMPL, ord);
    accept(SPEC, ord);
    assert_eq!(errs(IMPL, "trait T { fn f(&self) -> u8 ensures true, true; }"), [codes::UNEXPECTED_TOKEN]);
    accept(PROOF, "lemma sorted_pair<T: Ord>(a: T, b: T) requires T::le(a, b) ensures T::le(a, b) { T::le_refl(a); }");
    // ch. 01 §8.6 and §8.8, ch. 02 §11.1.
    accept(IMPL, "struct String { bytes: Vec<u8> } invariant |s| utf8(s.bytes@)\nfn next() {}");
    accept(
        IMPL,
        "type Handler = fn(req: &Request, st: &AppState) -> Result<Response, AppError> uses alloc, net requires wf_request(req) ensures is_ok(result) ==> true;",
    );
    accept(IMPL, "impl Queue { spec fn view(&self) -> Seq<u8> { self.items@ } }");
    // `str` is a reserved type name, so its declaration in ch. 01 §8.6 is not source text.
    assert!(!errs(IMPL, "type str = [u8] where utf8(self@);").is_empty());
    // ch. 01 §8.7.
    for head in ["i in a..b", "i in a..=b", "x in &v", "x in &mut v", "(i, x) in v.enumerate()", "x in v"] {
        accept(IMPL, &format!("fn t() {{ for {head} {{}} }}"));
    }
    // ch. 01 §8.9 and §8.10.
    accept(IMPL, "fn t() { let x = *b; let y = mem_replace(&mut p.f, x); mem_swap(&mut a[i], &mut a[j]); g(&mut a[lo..hi]); }");
    // ch. 09 §5: the signatures of the `sorted` acceptance package.
    accept(IMPL, "fn insertion_sort<T: Ord>(v: &mut [T]) {}\nfn binary_search<T: Ord>(v: &[T], k: &T) -> Result<usize, usize> { Err(0) }");
}

// ---- patterns ------------------------------------------------------------------------------

#[test]
fn patterns() {
    let m = accept_expr(
        "match r { Ok(Pair(a, _)) | Err(E::Gone) => a, Point { x: 0..=9, .. } => 1, (1, -2..=-1) => 2, Some(mut n) => n, _ => 0 }",
    );
    assert_eq!(
        m,
        "(match r (arm (or (tuple-struct Ok (tuple-struct Pair a _)) (tuple-struct Err E::Gone)) a) (arm (struct-pat Point (x (range 0 9)) ..) 1) (arm (tuple-pat 1 (range -2 -1)) 2) (arm (Some (mut n)) n) (arm _ 0))"
    );
    assert_eq!(exec_errs("match x { y => 1 }"), [codes::BAD_PATTERN]);
    assert_eq!(exec_errs("match x { 0..5 => 1, _ => 0 }"), [codes::BAD_PATTERN]);
    assert_eq!(exec_errs("match x { (1,) => 1, _ => 0 }"), [codes::BAD_PATTERN]);
    assert_eq!(exec_errs("match x { mut y => 1 }"), [codes::BAD_PATTERN]);
    accept(PROOF, "lemma l(o: Option<Pair>) { match o { Some(Pair(a, b)) => { assert a == a; } None => {} } }");
}

// ---- clauses and effects -------------------------------------------------------------------

#[test]
fn effects_and_brace_less_clause_terminators() {
    accept(IMPL, "fn f() uses io, alloc, fs, net, time, rand, env, thread {}");
    let d = diagnostics(IMPL, "fn f() uses ffi {}");
    assert_eq!(d, [(code(Unsupported::Effect), "not supported in 0.2: effect `ffi`".to_string())]);
    assert_eq!(errs(IMPL, "fn f() uses gpu {}"), [codes::BAD_EFFECT]);
    // The new clause positions end where 0.1's did: at a clause keyword or the body `{`.
    assert_eq!(
        accept_stmt("for x in v.iter() invariant x_ok(x) decreases n {}"),
        "(for x (method v iter) (clauses (invariant (spec (call x_ok x))) (decreases (spec n))) (block))"
    );
    assert_eq!(accept_stmt("loop decreases n - i {}"), "(loop (clauses (decreases (spec (- n i)))) (block))");
    assert_eq!(
        accept_expr("|x: u8| -> u8 requires x < 9 ensures result > x uses io { x + 1 }"),
        "(closure (params (x u8)) (ret u8) (clauses (requires (spec (< x 9))) (ensures (spec (> result x))) (uses io)) (block (tail (+ x 1))))"
    );
    assert_eq!(exec_errs("let f = |x: u8| -> u8 decreases x { x };"), [codes::CLAUSE_NOT_ALLOWED]);
    assert_eq!(errs(IMPL, "type F = fn(u8) invariant true;"), [codes::CLAUSE_NOT_ALLOWED]);
}

// ---- exclusions ----------------------------------------------------------------------------

#[test]
fn exclusions_are_refused_with_their_codes_and_0_2_messages() {
    for (role, src, u) in [
        (IMPL, "fn f(x: &dyn Show) {}", Unsupported::DynTrait),
        (IMPL, "fn f<T: dyn Show>() {}", Unsupported::DynTrait),
        (IMPL, "async fn f() {}", Unsupported::AsyncAwait),
        (IMPL, "fn f() { let x = g().await; }", Unsupported::AsyncAwait),
        (IMPL, "fn f() { let x = async { 1 }; }", Unsupported::AsyncAwait),
        (IMPL, "fn f() -> impl Show {}", Unsupported::Traits),
        (IMPL, "fn f(x: isize) {}", Unsupported::WideIntegers),
        (IMPL, "fn f() { let x = 1isize; }", Unsupported::WideIntegers),
        (IMPL, "trusted fn f() {}", Unsupported::TrustedFn),
        (IMPL, "extern fn f();", Unsupported::ExternFn),
        (IMPL, "fn f(p: *const u8) {}", Unsupported::RawPointers),
        (IMPL, "#[derive(Debug)] struct S {}", Unsupported::Macros),
        (IMPL, "fn f(x: f64) {}", Unsupported::FloatingPoint),
        (IMPL, "fn f(c: char) {}", Unsupported::CharType),
        (IMPL, "fn f() { let r = &x; }", Unsupported::LocalReferences),
    ] {
        let d = diagnostics(role, src);
        assert_eq!(d.len(), 1, "{src}: {d:?}");
        assert_eq!(d[0].0, u.code(), "{src}");
        assert!(d[0].1.starts_with("not supported in 0.2: "), "{src}: {}", d[0].1);
    }
    assert_eq!(diagnostics(IMPL, "fn f(x: isize) {}")[0].1, "not supported in 0.2: `isize`");
    assert_eq!(diagnostics(IMPL, "fn f() -> impl Show {}")[0].1, "not supported in 0.2: `impl Trait` types");
}

// ---- formatting ----------------------------------------------------------------------------

#[test]
fn canonical_layout_of_the_new_syntax() {
    let input = "trait Show:Eq{fn show(&self)->u8;spec fn ok(self)->bool;}\n\
        impl<T:Clone+Eq,const N:usize>Show for Buf<T,N>{fn show(&self)->u8{let (a,b)=self.pair();\
        for i in 0..N invariant i<=N{if let Some(x)=self.get::<u8>(i){continue;}}\
        'l:loop{break 'l;}a.0}spec fn ok(self)->bool{self.items@.len()>0}}\n\
        struct Span{lo:u32,hi:u32}invariant|s|s.lo<=s.hi\n\
        enum E<T>{A(T,),B{x:u8}}\n\
        type F=fn(x:u8)->u8 requires x>0;\n\
        fn g(v:Vec<u8>)->Result<u8,E>{let f=move|x:u8|x+1;let s=S{a:1,..base};h(&v[1..])?;Ok(f(v.len()))}\n";
    let expected = r#"trait Show: Eq {
    fn show(&self) -> u8;
    spec fn ok(self) -> bool;
}
impl<T: Clone + Eq, const N: usize> Show for Buf<T, N> {
    fn show(&self) -> u8 {
        let (a, b) = self.pair();
        for i in 0..N
            invariant i <= N
        {
            if let Some(x) = self.get::<u8>(i) {
                continue;
            }
        }
        'l: loop {
            break 'l;
        }
        a.0
    }
    spec fn ok(self) -> bool {
        self.items@.len() > 0
    }
}
struct Span {
    lo: u32,
    hi: u32,
} invariant |s| s.lo <= s.hi
enum E<T> {
    A(T),
    B { x: u8 },
}
type F = fn(x: u8) -> u8
    requires x > 0;
fn g(v: Vec<u8>) -> Result<u8, E> {
    let f = move |x: u8| x + 1;
    let s = S { a: 1, ..base };
    h(&v[1..])?;
    Ok(f(v.len()))
}
"#;
    let out = format(input).unwrap_or_else(|d| panic!("{}", render(input, &d)));
    assert_eq!(out, expected, "\n--- got ---\n{out}");
    assert_eq!(format(&out).unwrap(), out);
}

#[test]
fn long_generic_lists_and_closures_break_like_other_lists() {
    let long = "fn f(x: HashMap<SomeVeryLongTypeName, AnotherVeryLongTypeName, YetAnotherVeryLongTypeNameForWidth>) {}";
    let out = format(long).unwrap();
    assert!(out.lines().all(|l| l.len() <= 100), "{out}");
    assert_eq!(format(&out).unwrap(), out);
    accept(IMPL, long);
}

// ---- the 0.1 gate --------------------------------------------------------------------------

#[test]
fn constructs_beyond_0_1_are_named_with_their_0_1_codes() {
    for (role, src, expected) in [
        (IMPL, "trait T { fn f(&self); }", vec![code(Unsupported::Traits)]),
        (IMPL, "impl S { fn f(&self) { g::<u8>(); } }", vec![code(Unsupported::Methods)]),
        (IMPL, "partial fn f() {}", vec![code(Unsupported::PartialFn)]),
        (IMPL, "fn f<T>(x: T) {}", vec![code(Unsupported::Generics)]),
        (IMPL, "fn f(x: Result<u8, u8>, y: Vec<u8>, z: Box<u8>) {}", vec![code(Unsupported::ResultType), code(Unsupported::HeapAllocation), code(Unsupported::HeapAllocation)]),
        (IMPL, "fn f(x: (u8, u8)) { let y = x.0; }", vec![code(Unsupported::Tuples), code(Unsupported::Tuples)]),
        (IMPL, "enum E { A(u8) }", vec![code(Unsupported::EnumPayloads)]),
        (IMPL, "struct P(u8);", vec![code(Unsupported::Tuples)]),
        (IMPL, "fn f() { loop { break; } for i in 0..2 { continue; } }", vec![code(Unsupported::LoopLoops), code(Unsupported::Break), code(Unsupported::ForLoops), code(Unsupported::Continue)]),
        (IMPL, "fn f() { let c = |x: u8| x; }", vec![code(Unsupported::Closures)]),
        (IMPL, "fn f(x: u128) { let y = 1i128; }", vec![code(Unsupported::WideIntegers), code(Unsupported::WideIntegers)]),
        (IMPL, "fn f() uses alloc {}", vec![code(Unsupported::Effect)]),
        (IMPL, "fn f() { g(&a[1..]); h(\"s\"); }", vec![code(Unsupported::ElementBorrows), code(Unsupported::StringValues)]),
        (IMPL, "fn f() { let x = v.first(); }", vec![code(Unsupported::Methods)]),
        (IMPL, "#[derive(Clone)] struct S {}", vec![codes::BAD_ATTRIBUTE.to_string()]),
        (IMPL, "fn f() { let (a, b) = p; let Some(x) = o else { return; }; }", vec![code(Unsupported::Tuples), codes::BAD_PATTERN.to_string(), codes::UNEXPECTED_TOKEN.to_string()]),
        (IMPL, "fn f() { let x = g()?; *y = 1; }", vec![codes::UNEXPECTED_TOKEN.to_string(), codes::UNEXPECTED_TOKEN.to_string()]),
        (IMPL, "fn f() { match o { Some(x) | None => {} } }", vec![codes::BAD_PATTERN.to_string()]),
        (IMPL, "struct S { a: u8 } invariant |s| s.a > 0", vec![codes::UNEXPECTED_TOKEN.to_string()]),
    ] {
        assert_eq!(beyond_0_1(role, src), expected, "{src}");
    }
}

#[test]
fn the_0_1_corpus_and_fixtures_are_within_0_1() {
    for (name, src) in CORPUS {
        let role = FileRole::from_path(name).map(|(r, _)| r).unwrap_or(IMPL);
        assert_eq!(beyond_0_1(role, src), Vec::<String>::new(), "{name}");
    }
    for (path, role, src) in fixtures() {
        assert_eq!(beyond_0_1(role, &src), Vec::<String>::new(), "{}", path.display());
    }
}

// ---- forms of `std` (L12's requests settled by the spec) -------------------------------------

#[test]
fn host_record_window_clause_and_written_term() {
    // ch. 04 §9.12 H3/H4: `writes out[a .. b]` on a fn, and `written(out)` as an ordinary call.
    let tree = accept(
        SPEC,
        "pub fn os_x25519_public(sk: &[u8], out: &mut [u8]) -> i64
             ensures (-4095 <= result && result <= -1) || (result == 32)
             writes out[0 .. 32]
             ensures result >= 0 ==> written(out) == x25519_public_of(sk@);",
    );
    assert!(tree.contains("(writes out (spec 0) (spec 32))"), "{tree}");
    assert!(tree.contains("(call written out)"), "{tree}");
    let tree = accept(SPEC, "pub fn os_read(h: i64, out: &mut [u8], start: usize, n: usize) -> i64 uses fs writes out[start .. start + n];");
    assert!(tree.contains("(uses fs) (writes out (spec start) (spec (+ start n)))"), "{tree}");
    // Canonical form: like a subslice, on its own clause line.
    assert_eq!(
        format("pub fn r(out: &mut [u8]) -> i64 writes out[0 .. out.len()];\n").unwrap(),
        "pub fn r(out: &mut [u8]) -> i64\n    writes out[0..out.len()];\n"
    );
    // `writes` is not a keyword.
    accept_stmt("let writes = 1;");
    // Only a fn takes it.
    assert_eq!(errs(SPEC, "spec fn f(x: Seq<u8>) -> u8 writes x[0..1] { 1 }"), [codes::CLAUSE_NOT_ALLOWED]);
    assert_eq!(exec_errs("while c invariant true writes b[0..1] decreases n {}"), [codes::CLAUSE_NOT_ALLOWED]);
    assert_eq!(beyond_0_1(SPEC, "pub fn r(out: &mut [u8]) -> i64 writes out[0..1];"), [codes::UNEXPECTED_TOKEN]);
}

#[test]
fn uninterpreted_spec_functions_in_spec_files() {
    // ch. 04 §9.12 H4: `F` is an uninterpreted spec function, declared without a body.
    let tree = accept(SPEC, "pub spec fn x25519_public_of(sk: Seq<u8>) -> Seq<u8>;");
    assert_eq!(tree, "(file spec (item pub (spec-fn x25519_public_of (params (param sk (Seq u8))) (ret (Seq u8)))))");
    // Like a contract declaration, it belongs in a .spec.mkt file.
    assert_eq!(errs(IMPL, "spec fn f(x: u8) -> u8;"), [codes::FN_BODY_ROLE]);
    assert_eq!(errs(PROOF, "spec fn f(x: u8) -> u8;"), [codes::FN_BODY_ROLE]);
    assert_eq!(beyond_0_1(SPEC, "spec fn f(x: u8) -> u8;"), [codes::UNEXPECTED_TOKEN]);
}

#[test]
fn built_in_type_names_begin_paths() {
    // The functions of the impls `std` gives the built-in types (ch. 01 §8.5, ch. 05 §11.2).
    let tree = accept(SPEC, "example u64::cmp(1u64, 2u64) == Ordering::Less;\nexample Option::is_some(Some(1u8)) == true;");
    assert!(tree.contains("(example u64::cmp"), "{tree}");
    assert!(tree.contains("(example Option::is_some"), "{tree}");
    assert_eq!(accept_expr("u8::default()"), "(call u8::default)");
    assert_eq!(accept_expr("u128::from(x)"), "(call u128::from x)");
    assert_eq!(accept_expr("bool::eq(&a, &b)"), "(call bool::eq (& a) (& b))");
    assert_eq!(accept_expr("Option::map(o, f)"), "(call Option::map o f)");
    // The integer bounds stay what they were.
    assert_eq!(accept_expr("u64::MAX"), "u64::MAX");
    assert_eq!(accept_expr("i128::MIN"), "i128::MIN");
    // A type is still not an expression.
    assert_eq!(exec_errs("let v = u64;"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(beyond_0_1(SPEC, "example u64::cmp(1u64, 2u64) == Ordering::Less;"), [code(Unsupported::Methods)]);
    assert_eq!(beyond_0_1(IMPL, "fn f() { let x = u8::default(); }"), [code(Unsupported::Methods)]);
}

#[test]
fn linear_structs_in_spec_files() {
    // ch. 01 §8.3: the parser takes `#[linear]`; only the 0.1 gate refuses it.
    let tree = accept(SPEC, "#[linear]\npub struct File {\n    h: i64,\n}\n");
    assert_eq!(tree, "(file spec (item (attr linear) pub (struct File (field h i64))))");
    assert_eq!(beyond_0_1(SPEC, "#[linear] pub struct File { h: i64 }"), [codes::BAD_ATTRIBUTE]);
    // D-212: `#[clear_registers]` is a 0.2 attribute.
    assert_eq!(beyond_0_1(IMPL, "#[clear_registers] fn f() {}"), [codes::BAD_ATTRIBUTE]);
}
