use super::*;
use crate::debug;

#[test]
fn grouped_imports_keep_member_spans_and_require_services() {
    let src = "use calico::{m, e, o, w,};";
    let parsed = parse(FileId(2), Some(FileRole::Impl), src);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    let ItemKind::Use(u) = &parsed.file.items[0].kind else { panic!() };
    assert_eq!(u.module.name, "calico");
    let names: Vec<_> = u.names().iter().map(|n| &src[n.span.lo as usize..n.span.hi as usize]).collect();
    assert_eq!(names, ["m", "e", "o", "w"]);
    let old = crate::profile::constructs_beyond_0_1(&parsed.file);
    assert_eq!(old.len(), 1);
    assert_eq!(old[0].code, codes::UNEXPECTED_TOKEN);
    for bad in [
        "use m::{};", "use m::{,x};", "use m::{x,,y};", "use m::{x y};", "use m::{x,*};",
        "use m::n::{x};", "use m::{n::x};", "use std::m::n::{x};", "use m::{x}::y;", "pub use m::{x};",
    ] {
        let parsed = parse(FileId(2), Some(FileRole::Impl), bad);
        assert!(parsed.diags.has_errors(), "accepted {bad}");
    }
}

#[test]
fn standard_library_qualification_is_a_services_feature() {
    let src = "use std :: cmp :: max;
               fn choose(a: std::num::Word) -> u8 {
                   assert true by unfold(std::cmp::law);
                   std::cmp::max::<u8>(a, 2)
               }";
    let parsed = parse(FileId(4), Some(FileRole::Impl), src);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    let ItemKind::Use(u) = &parsed.file.items[0].kind else { panic!() };
    assert_eq!(u.module.name, "std::cmp");
    assert_eq!(&src[u.module.span.lo as usize..u.module.span.hi as usize], "std :: cmp");
    let old = crate::profile::constructs_beyond_0_1(&parsed.file);
    assert_eq!(old.iter().filter(|d| d.code == "E0224").count(), 4, "{old:?}");
    for bad in ["use m::n::item;", "use std::m::n::item;", "fn f() { m::n::item() }", "fn f() { std::m::n::item() }"] {
        let rejected = parse(FileId(4), Some(FileRole::Impl), bad);
        assert!(rejected.diags.iter().any(|d| d.code == "E0224"), "{bad}: {:?}", rejected.diags);
    }
}

#[test]
fn specification_operators_keep_their_binding_across_formatting() {
    for (expression, expected) in [
        (
            "x as% u8 +% y *% z <<% 2 >> 1",
            "(>> (<<% (+% (as% x u8) (*% y z)) 2) 1)",
        ),
        (
            "a || b ==> c && d ==> e <==> !ready",
            "(<==> (==> (|| a b) (==> (&& c d) e)) (not ready))",
        ),
        (
            "exists |i in a|mask..(n|mask)| lo<=s[i]<hi",
            "(exists (binders (i in (| a mask) (paren (| n mask)))) (chain lo <= (index s i) < hi))",
        ),
        (
            "old(s).update(0,v).subrange(0,n)[i].flag",
            "(. (index (subrange (update (old s) 0 v) 0 n) i) flag)",
        ),
        (
            "match o { Some(v) => v as i32, None => -128i8 as i32 } + 1",
            "(+ (match o (arm (Some v) (as v i32)) (arm None (as (neg 128i8) i32))) 1)",
        ),
        (
            "(m::Record{tag:Tag::Ready,data:[0xF0u8;2]}).data[1] & MASK == 0",
            "(== (& (index (. (paren (struct-lit m::Record (tag Tag::Ready) (data (repeat 0xF0u8 2)))) data) 1) MASK) 0)",
        ),
    ] {
        let source = format!("spec fn value() -> bool {{ {expression} }}");
        for text in [&source, &crate::format(&source).unwrap()] {
            let parsed = parse(FileId(2), Some(FileRole::Spec), text);
            assert!(parsed.diags.is_empty(), "{expression}: {:?}", parsed.diags);
            let [item] = parsed.file.items.as_slice() else { panic!("{text}") };
            let ItemKind::SpecFn(f) = &item.kind else { panic!("{text}") };
            let ExprKind::Block(b) = &f.body.as_ref().unwrap().expr.kind else { panic!("{text}") };
            let tail = b.tail.as_ref().unwrap();
            assert_eq!(debug::print_expr(tail, false), expected, "{expression}");
        }
    }
}

#[test]
fn unsplit_tokens_keep_lexer_spans_and_comments() {
    let source = "fn f() { let x: Option<u8> = None; /* shift */ y >>= 2; assert y >= 0; }";
    let file = FileId(7);
    let lexed = lexer::lex(file, source);
    let parsed = parse(file, Some(FileRole::Impl), source);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    assert_eq!(parsed.tokens, lexed.tokens);
    assert_eq!(parsed.comments, lexed.comments);
}

#[test]
fn type_closers_and_shift_assignments_keep_distinct_token_spans() {
    let source = "fn fill(){let a:Option<u8>=None;let b:Option<Option<u8>>=Some(a);b>>=2;let v=x>>n;assert v>=0;}";
    let file = FileId(42);
    let parsed = parse(file, Some(FileRole::Impl), source);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    for (start, spelling, pieces) in [
        ("u8>=None", ">=", &[P::Gt, P::Eq][..]),
        ("u8>>=Some", ">>=", &[P::Gt, P::Gt, P::Eq][..]),
        ("b>>=2", ">>=", &[P::ShrAssign][..]),
        ("x>>n", ">>", &[P::Shr][..]),
        ("v>=0", ">=", &[P::Ge][..]),
    ] {
        let lo = source.find(start).unwrap() + start.find(spelling).unwrap();
        let hi = lo + spelling.len();
        let tokens = parsed.tokens.iter().filter(|t| (lo..hi).contains(&(t.span.lo as usize))).collect::<Vec<_>>();
        assert_eq!(tokens.len(), pieces.len(), "{start}");
        let mut cursor = lo;
        for (token, punct) in tokens.iter().zip(pieces) {
            let end = cursor + punct.as_str().len();
            assert_eq!(token.kind, T::Punct(*punct), "{start}");
            assert_eq!(token.span, Span::new(file, cursor as u32, end as u32), "{start}");
            cursor = end;
        }
        assert_eq!(cursor, hi, "{start}");
    }
}

#[test]
fn recoverable_errors_identify_the_original_bytes_and_keep_the_following_item() {
    use FileRole::{Impl, Proof, Spec};
    let cases = [
        (Impl, "fn read() { let n = src.«len(0)»; }", codes::BUILTIN_ARITY),
        (Spec, "spec fn p() -> bool { x.«concat()» == x }", codes::BUILTIN_ARITY),
        (Proof, "lemma p() { prove(«&»buf); }", codes::MISPLACED_BORROW),
        (Proof, "lemma p() { assert ok by «unknown»; }", codes::UNKNOWN_HINT),
        (Proof, "lemma p() { let «mut» a = 1; }", codes::IMMUTABLE_GHOST),
        (Impl, "fn f() { check(&mut «m::scratch_bytes(n)»); }", codes::NOT_A_PLACE),
        (Impl, "fn f() { check(&mut «p.data(i).tag»); }", codes::NOT_A_PLACE),
        (Impl, "fn f() { check(&mut «p.data[..i][0]»); }", codes::NOT_A_PLACE),
        (Impl, "fn f() { let s = «a[1..]»; }", codes::MISPLACED_BORROW),
        (Impl, "fn f() { let x = g().«await»; }", Unsupported::AsyncAwait.code()),
        (Impl, "fn f() { «'a»: { g(); } }", Unsupported::NonLoopLabels.code()),
        (Spec, "spec fn f() -> bool { g(«|»x| x) }", codes::EXEC_ONLY_IN_SPEC),
        (Impl, "#[derive(Copy, «Debug»)] struct S {}", Unsupported::Macros.code()),
        (Impl, "impl «Drop» for S {}", Unsupported::DropImpls.code()),
        (Impl, "fn f() uses «ffi» {}", Unsupported::Effect.code()),
        (Impl, "fn f() { let b = x < y «<=» z; }", codes::EXEC_COMPARISON_CHAIN),
        (Impl, "fn f() ensures old(«result») <= result {}", codes::MISPLACED_RESULT),
        (Impl, "fn f() { let b = «self» == 0; }", codes::MISPLACED_SELF),
        (Spec, "spec fn f() -> bool { forall |i: int, «i» in 0..1| true }", codes::DUPLICATE_BINDER),
        (Spec, "spec fn f() -> bool { true <==> false «<==>» true }", codes::IFF_CHAIN),
        (Spec, "pub fn «f»() {}", codes::FN_BODY_ROLE),
        (Proof, "const «C»: u8 = 3;", codes::ITEM_NOT_ALLOWED_IN_ROLE),
        (Impl, "type T = Option<«&»u8>;", Unsupported::StoredReferences.code()),
        (Impl, "fn f() { let p: «&»u8 = 1; }", Unsupported::LocalReferences.code()),
        (Spec, "spec fn f(x: «&»[u8]) -> bool { true }", codes::MISPLACED_REFERENCE_TYPE),
        (Impl, "#[test] «#[test]» fn duplicate() {}", codes::BAD_ATTRIBUTE),
        (Impl, "fn f() { match x { -1 => f()«» _ => {} } }", codes::MISSING_ARM_COMMA),
        (Impl, "fn f() uses io, «io» {}", codes::BAD_EFFECT),
        (Impl, "fn f() { let b = «0b201»; }", codes::MALFORMED_INT),
    ];
    let file = FileId(23);
    for (role, marked, code) in cases {
        let (before, rest) = marked.split_once('«').unwrap();
        let (token, after) = rest.split_once('»').unwrap();
        let prefix = format!("// 日本語\n{before}");
        let source = format!("{prefix}{token}{after}\nspec fn next() -> bool {{ true }}");
        let parsed = parse(file, Some(role), &source);
        let diagnostics = parsed.diags.into_vec();
        let [d] = diagnostics.as_slice() else { panic!("{marked}: {diagnostics:?}") };
        assert_eq!(d.code, code, "{marked}");
        assert_eq!(d.span, Span::new(file, prefix.len() as u32, (prefix.len() + token.len()) as u32), "{marked}");
        assert_eq!(parsed.file.items.last().unwrap().kind.name().unwrap().name, "next", "{marked}");
    }
}

#[test]
fn recovers_outside_nested_delimiters_in_executable_and_proof_blocks() {
    let code = "fn f() {
        let bad = g(1, [2, (3 + )], h({ inner(); 4 }));
        check(&mut scratch_bytes(16));
        let bad2 = if (+bad) { skipped(); } else { skipped_too(); };
        return 7;
    }";
    let parsed = parse(FileId(5), Some(FileRole::Impl), code);
    let actual = parsed.diags.iter().map(|d| d.code.as_str()).collect::<Vec<_>>();
    assert_eq!(actual, [codes::UNEXPECTED_TOKEN, codes::UNEXPECTED_TOKEN]);
    assert_eq!(
        debug::file_sexp(&parsed.file, false).compact(),
        "(file impl (item (fn f (params) (body (block (expr (call check (&mut (call scratch_bytes 16)))) (return 7))))))"
    );

    let proof = "lemma p() { if ready { assert v by Bogus; prove(v); } else { assume ok; } assert done; }";
    let parsed = parse(FileId(5), Some(FileRole::Proof), proof);
    let actual = parsed.diags.iter().map(|d| d.code.as_str()).collect::<Vec<_>>();
    assert_eq!(actual, [codes::UNKNOWN_HINT]);
    assert_eq!(
        debug::file_sexp(&parsed.file, false).compact(),
        "(file proof (item (lemma p (params) (body (proof-block (proof-if (spec ready) (proof-block (lemma-call prove (spec v))) (else (proof-block (assume (spec ok))))) (assert (spec done)))))))"
    );
}

#[test]
fn unsupported_declarations_do_not_publish_their_nested_items() {
    let file = FileId(37);
    for (declaration, kind, token) in [
        ("async fn leaked() { if ok { f(); } }", Unsupported::AsyncAwait, "async"),
        ("extern fn leaked();", Unsupported::ExternFn, "extern"),
        ("macro_rules! emit { () => { fn leaked() {} } }", Unsupported::Macros, "macro_rules"),
        ("mod nested { pub const LEAK: u8 = 0; }", Unsupported::NestedModules, "{"),
    ] {
        let source = format!("{declaration}\n/// visible\n#[test] fn retained() {{}}");
        let parsed = parse(file, Some(FileRole::Impl), &source);
        let errors = parsed.diags.into_vec();
        let [error] = errors.as_slice() else { panic!("{declaration}: {errors:?}") };
        assert_eq!(error.code, kind.code());
        assert_eq!(&source[error.span.lo as usize..error.span.hi as usize], token);
        assert_eq!(
            debug::file_sexp(&parsed.file, false).compact(),
            r#"(file impl (item (doc " visible") (attr test) (fn retained (params) (body (block)))))"#,
            "{declaration}"
        );
    }
}

#[test]
fn restores_scoped_keywords_after_an_incomplete_expression() {
    let source = "type Invalid = u8 where self + ;
        fn wrong() requires self > 0 {}
        fn broken() ensures old(1 + ) == 1 {}
        fn valid() ensures result > old(0) { result }";
    let file = FileId(31);
    let parsed = parse(file, Some(FileRole::Impl), source);
    let errors = parsed
        .diags
        .iter()
        .map(|d| (d.code.as_str(), &source[d.span.lo as usize..d.span.hi as usize]))
        .collect::<Vec<_>>();
    assert_eq!(
        errors,
        [
            (codes::UNEXPECTED_TOKEN, ";"),
            (codes::MISPLACED_SELF, "self"),
            (codes::UNEXPECTED_TOKEN, ")"),
            (codes::SPEC_ONLY_IN_EXEC, "result"),
        ]
    );
    let names = parsed.file.items.iter().map(|i| i.kind.name().unwrap().name.as_str()).collect::<Vec<_>>();
    assert_eq!(names, ["wrong", "valid"]);
}

#[test]
fn a_depth_error_does_not_discard_neighboring_expressions() {
    let count = MAX_NESTING + 1;
    let expressions = [
        format!("{}1{}", "(".repeat(count), ")".repeat(count)),
        format!("1{}", " + 1".repeat(count)),
        format!("1{}", " as u8".repeat(count)),
        format!("x{}", ".field".repeat(count)),
    ];
    for expression in expressions {
        let source = format!("fn recover() {{ first(); let too_deep = {expression}; last(); }}");
        let file = FileId(53);
        let parsed = parse(file, Some(FileRole::Impl), &source);
        let errors = parsed.diags.into_vec();
        let [d] = errors.as_slice() else { panic!("{expression}: {errors:?}") };
        assert_eq!(d.code, codes::TOO_DEEP);
        let lo = source.find(&expression).unwrap();
        assert_eq!(d.span.file, file);
        assert!((lo..lo + expression.len()).contains(&(d.span.lo as usize)), "{d:?}");
        assert_eq!(
            debug::file_sexp(&parsed.file, false).compact(),
            "(file impl (item (fn recover (params) (body (block (expr (call first)) (expr (call last)))))))",
            "{expression}"
        );
    }
}

#[test]
fn long_binder_lists_report_each_repeated_name_in_source_order() {
    let names = (0..2048).map(|i| format!("x{i}: int")).collect::<Vec<_>>().join(", ");
    let src = format!("spec fn p() -> bool {{ forall |{names}, x0: int, x2047 in 0..1, x0: int| true }}");
    let parsed = parse(FileId(3), Some(FileRole::Spec), &src);
    let duplicates = parsed.diags.iter().map(|d| {
        assert_eq!(d.code, codes::DUPLICATE_BINDER);
        &src[d.span.lo as usize..d.span.hi as usize]
    }).collect::<Vec<_>>();
    assert_eq!(duplicates, ["x0", "x2047", "x0"]);
}

#[test]
fn repeated_attributes_keep_error_precedence_and_earlier_arguments() {
    let src = "#[derive(Copy, Copy, Other, Eq)] #[derive(Clone, Eq, Copy)] #[derive(Clone)] struct S {}";
    let parsed = parse(FileId(3), Some(FileRole::Impl), src);
    let ds = parsed.diags.into_vec();
    assert_eq!(ds.len(), 3);
    assert_eq!(ds[0].code, Unsupported::Macros.code());
    assert_eq!(&src[ds[0].span.lo as usize..ds[0].span.hi as usize], "Other");
    assert_eq!(ds[1].message, "`Eq` is derived twice");
    assert_eq!(ds[2].message, "`Clone` is derived twice");

    let src = r#"#[contract_cases("x")] #[contract_cases("y")] #[contract_model("z")] #[contract_cases("k")] fn f() {}"#;
    let parsed = parse(FileId(3), Some(FileRole::Impl), src);
    let ds = parsed.diags.into_vec();
    assert_eq!(ds.len(), 3);
    assert_eq!(ds[0].message, "duplicate attribute `contract_cases`");
    for d in &ds[1..] {
        assert_eq!(d.message, "a function cannot declare both contract cases and a contract model");
    }
}
