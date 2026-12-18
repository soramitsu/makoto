//! Check the first diagnostic and its exact source range. Brackets «…» mark
//! that range in each case, including empty insertion points.
use super::*;
use codes::*;

fn check(role: FileRole, cases: &[(&str, &str)]) {
    let mut failures = vec![];
    for &(marked, expected) in cases {
        let (left, rest) = marked.split_once('«').unwrap();
        let (token, right) = rest.split_once('»').unwrap();
        let file = FileId(23);
        let source = format!("{left}{token}{right}");
        let span = Span::new(file, left.len() as u32, (left.len() + token.len()) as u32);
        let (_, errors) = parse_file(file, role, &source);
        if !errors.iter().next().is_some_and(|d| d.code == expected && d.span == span) {
            failures.push(format!("{marked}: expected {expected} at {span:?}, got {:?}", errors.iter().next()));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn declaration_roles_attributes_and_parameter_forms() {
    check(
        FileRole::Spec,
        &[
            ("fn «f»() {}", FN_BODY_ROLE),
            ("lemma «f»() {}", ITEM_NOT_ALLOWED_IN_ROLE),
            ("«#[inline(always)]» fn f();", BAD_ATTRIBUTE),
            ("«#[err_only_on_alloc_failure(x)]» fn f();", BAD_ATTRIBUTE),
            ("«#[err_only_on_alloc_failure]» fn f<T>(x: T);", BAD_ATTRIBUTE),
            ("#[err_only_on_alloc_failure] «#[err_only_on_alloc_failure]» fn f();", BAD_ATTRIBUTE),
            ("impl T { «#[err_only_on_alloc_failure]» fn f(); }", BAD_ATTRIBUTE),
        ],
    );
    check(FileRole::Proof, &[("fn «f»() {}", ITEM_NOT_ALLOWED_IN_ROLE)]);
    check(
        FileRole::Impl,
        &[
            ("fn «f»();", FN_BODY_ROLE),
            ("«#[test]» struct S {}", BAD_ATTRIBUTE),
            ("«#[inline]» fn f() {}", BAD_ATTRIBUTE),
            ("«#[err_only_on_alloc_failure]» fn f() {}", BAD_ATTRIBUTE),
            ("#[derive(Copy, «Debug»)] struct S {}", "E0223"),
            ("«#[derive(Copy)]» fn f() {}", BAD_ATTRIBUTE),
            ("#[derive(Copy)] «#[derive(Copy)]» struct S {}", BAD_ATTRIBUTE),
            ("«#[typo]» fn f() {}", BAD_ATTRIBUTE),
            ("«#[test]» mod m;", MODIFIER_NOT_ALLOWED),
            ("«pub» mod m;", MODIFIER_NOT_ALLOWED),
            ("fn «_»() {}", UNEXPECTED_TOKEN),
            ("fn f(«mut» x:u8) {}", UNEXPECTED_TOKEN),
            ("fn f(&mut self«:» Self) {}", UNEXPECTED_TOKEN),
            ("axiom a(«self»);", MISPLACED_SELF),
            ("fn f(«(»x,y):u8) {}", UNEXPECTED_TOKEN),
            ("struct S(«)»;", UNEXPECTED_TOKEN),
            ("enum E { A«()» }", UNEXPECTED_TOKEN),
            ("trait T { «pub» fn f(); }", MODIFIER_NOT_ALLOWED),
            ("impl S { «type» T = u8; }", "E0232"),
            ("impl «Drop» for S {}", "E0233"),
            ("fn f<«'a»>() {}", "E0227"),
            ("struct S«;»", UNEXPECTED_TOKEN),
            ("enum E «{}»", EMPTY_ENUM),
            ("enum E { A «=» 0 }", UNEXPECTED_TOKEN),
            ("spec fn f() «{» 1 }", UNEXPECTED_TOKEN),
            ("lemma f() «->» bool {}", UNEXPECTED_TOKEN),
            ("axiom f() «{»}", UNEXPECTED_TOKEN),
            ("use data«;»", UNEXPECTED_TOKEN),
            ("use data::«*»;", UNEXPECTED_TOKEN),
            ("use data::sub«::»item;", "E0224"),
        ],
    );
}

#[test]
fn contract_model_is_a_single_digest_on_a_total_free_function() {
    let pin = format!("sha256:{}", "0123456789abcdef".repeat(4));
    let model = format!(r#"#[contract_model("{pin}")]"#);
    let cases = r#"#[contract_cases("(1) => (1)")]"#;
    for bad in [
        "#[contract_model]".to_string(),
        model.replace(&pin, "sha256:abc"),
        model.replace("sha256:", "sha512:"),
        model.replace(&pin, &format!("sha256:{}", "A".repeat(64))),
        model.replace(&pin, &format!(r#"{pin}", "{pin}"#)),
        format!(r#"#[contract_cases("model:{pin}")]"#),
        format!(r#"#[contract_cases("(1) => (1)", "\x6dodel:{pin}")]"#),
    ] {
        check(FileRole::Impl, &[(&format!("«{bad}» fn f() {{}}"), BAD_ATTRIBUTE)]);
    }
    for marked in [
        format!("{model} «{model}» fn f() {{}}"),
        format!("{model} «{cases}» fn f() {{}}"),
        format!("{cases} «{model}» fn f() {{}}"),
        format!("«{model}» partial fn f() {{}}"),
        format!("«{model}» fn f<T>(x: T) {{}}"),
        format!("impl T {{ «{model}» fn f() {{}} }}"),
        format!("«{model}» struct T {{ x: u8 }}"),
        format!("«{model}» spec fn f() -> bool {{ true }}"),
    ] {
        check(FileRole::Impl, &[(&marked, BAD_ATTRIBUTE)]);
    }
    let formatted = format(&format!("{model}fn f(){{}}")).unwrap();
    assert!(formatted.contains(&pin));
    assert_eq!(formatted, format(&formatted).unwrap());
}

#[test]
fn contract_context_and_clause_ownership() {
    check(
        FileRole::Impl,
        &[
            ("fn f() uses io «uses» io {}", DUPLICATE_CLAUSE),
            ("fn f() decreases 1 «decreases» 2 {}", DUPLICATE_CLAUSE),
            ("fn f() «invariant» true {}", CLAUSE_NOT_ALLOWED),
            ("spec fn f() -> int «uses» io { 0 }", CLAUSE_NOT_ALLOWED),
            ("lemma f() «uses» io {}", CLAUSE_NOT_ALLOWED),
            ("axiom f() «decreases» 1;", CLAUSE_NOT_ALLOWED),
            ("fn f() { while true «ensures» true {} }", CLAUSE_NOT_ALLOWED),
            ("fn f() uses «mystery» {}", BAD_EFFECT),
            ("fn f() uses «ffi» {}", "E0228"),
            ("fn f() { let g = |x: u8| -> u8 «decreases» x { x }; }", CLAUSE_NOT_ALLOWED),
            ("fn f() requires «{» true } {}", BLOCK_CONDITION),
            ("fn f() requires «result» {}", MISPLACED_RESULT),
            ("spec fn f() -> int { «unreachable» }", EXEC_ONLY_IN_SPEC),
            ("spec fn f() -> int { let «mut» n = 1; n }", BAD_SPEC_BLOCK),
            ("spec fn f() -> int { «}»", BAD_SPEC_BLOCK),
            ("spec fn f() -> int { «assert» true; 0 }", BAD_SPEC_BLOCK),
            ("spec fn f() -> int { 0«;» }", BAD_SPEC_BLOCK),
            ("spec fn f() -> int { n «=» 2 }", BAD_SPEC_BLOCK),
            ("spec fn f() -> int { g(«&»x) }", MISPLACED_BORROW),
            ("lemma f() { «ghost» let n = 1; }", UNEXPECTED_TOKEN),
            ("lemma f() { g«;» }", UNEXPECTED_TOKEN),
            ("lemma f() { if «{» true } {} }", BLOCK_CONDITION),
            ("lemma f() { match «{» true } {} }", BLOCK_CONDITION),
            ("lemma f() { match n { _ => «assert» true; } }", UNEXPECTED_TOKEN),
            ("lemma f() { assert true by «mistake»; }", UNKNOWN_HINT),
            ("lemma f() { assert forall |x«|» true; }", UNEXPECTED_TOKEN),
        ],
    );
}

#[test]
fn types_expressions_and_assignment_sites() {
    check(
        FileRole::Impl,
        &[
            ("type T = «[u8»];", MISPLACED_REFERENCE_TYPE),
            ("type T = «(u8»);", UNEXPECTED_TOKEN),
            ("type T = Option«;»", UNEXPECTED_TOKEN),
            ("type T = «dyn» Trait;", "E0230"),
            ("type T = «impl» Trait;", "E0205"),
            ("type T = «isize»;", "E0218"),
            ("type T = «(u8,)»;", UNEXPECTED_TOKEN),
            ("type T = u8 «requires» true;", UNEXPECTED_TOKEN),
            ("fn f() { let x = «a[1..]»; }", MISPLACED_BORROW),
            ("fn f() { let x = t.«01»; }", UNEXPECTED_TOKEN),
            ("fn f() { let x = g().«await»; }", "E0231"),
            ("fn f() { «'a»: { } }", "E0234"),
            ("fn f() { «#[unroll]» return; }", BAD_ATTRIBUTE),
            ("fn f() { «;» }", UNEXPECTED_TOKEN),
            ("fn f() { let x = 1«»\r\nlet y = 2; }", MISSING_SEMICOLON),
            ("fn f() { let x«;» }", LET_WITHOUT_INIT),
            ("fn f() { ghost let «mut» n = 1; }", IMMUTABLE_GHOST),
            ("fn f() { «g()» = 1; }", NOT_A_PLACE),
            ("fn f() { x «+%=» 1; }", WRAPPING_COMPOUND_ASSIGN),
            ("fn f() { while «{» true } {} }", BLOCK_CONDITION),
            ("fn f() { g(«&&»x); }", "E0214"),
            ("fn f() { let x = «\"abc\"»; }", "E0216"),
            ("fn f() { let x = «_»; }", UNEXPECTED_TOKEN),
            ("fn f() { let x = «return»; }", UNEXPECTED_TOKEN),
            ("fn f() { let x = «while» true {}; }", UNEXPECTED_TOKEN),
            ("fn f() { let x = «Option»; }", UNEXPECTED_TOKEN),
            ("fn f() { let x = u8«;» }", UNEXPECTED_TOKEN),
            ("fn f() { let x = u8::«3»; }", UNEXPECTED_TOKEN),
            ("fn f() { let x = Seq::«new»(); }", UNEXPECTED_TOKEN),
            ("fn f() { let x = S { ..base«,» }; }", UNEXPECTED_TOKEN),
            ("fn f() { let x = S { n «}»; }", UNEXPECTED_TOKEN),
            ("fn f() { if true {} else «return»; }", UNEXPECTED_TOKEN),
        ],
    );
}

#[test]
fn match_syntax_reports_the_invalid_part_of_the_arm() {
    check(
        FileRole::Impl,
        &[
            ("fn f() { match n { Some(x) => 0, «mut y» => 1 } }", BAD_PATTERN),
            ("fn f() { match n { -«x» => 0 } }", UNEXPECTED_TOKEN),
            ("fn f() { match n { «x» => 0 } }", BAD_PATTERN),
            ("fn f() { match n { «(x)» => 0 } }", BAD_PATTERN),
            ("fn f() { match n { 1 «||» 2 => 0 } }", UNEXPECTED_TOKEN),
            ("fn f() { match n { 1«..»2 => 0 } }", BAD_PATTERN),
            ("fn f() { match n { _ => «return» } }", ARM_NEEDS_BLOCK),
            ("fn f() { match n { _ => x «=» 1 } }", ARM_NEEDS_BLOCK),
        ],
    );
}
