use super::*;

#[test]
fn pattern_exhaustiveness_and_constructor_types_agree_across_expression_modes() {
    use codes::*;
    let schema = "enum Shade { Light, Dark } enum Other { Light }";
    for (ty, input, arms, code) in [
        ("Shade", "Shade::Dark", "Shade::Dark => 1", NON_EXHAUSTIVE),
        (
            "Shade",
            "Shade::Dark",
            "Other::Light => 1, _ => 0",
            BAD_PATTERN,
        ),
        (
            "Shade",
            "Shade::Dark",
            "Shade::Missing => 1, _ => 0",
            UNKNOWN_MEMBER,
        ),
        ("Shade", "Shade::Dark", "true => 1, false => 0", BAD_PATTERN),
        (
            "bool",
            "true",
            "true => 1, true => 2, false => 0",
            BAD_PATTERN,
        ),
        ("bool", "true", "_ => 0, false => 1", BAD_PATTERN),
        ("Option<u8>", "None", "None => 0", NON_EXHAUSTIVE),
        (
            "Option<u8>",
            "None",
            "Some(_) => 1, Some(_) => 2, None => 0",
            BAD_PATTERN,
        ),
        ("Option<u8>", "None", "false => 1, _ => 0", BAD_PATTERN),
    ] {
        let source = format!("{schema} const X: {ty} = {input};");
        for item in [
            format!("const N: u8 = match X {{ {arms} }};"),
            format!("spec fn n() -> u8 {{ match X {{ {arms} }} }}"),
            format!("fn n() -> u8 {{ match X {{ {arms} }} }}"),
        ] {
            reject(&format!("{source} {item} fn main() {{}}"), code);
        }
    }
}

#[test]
fn malformed_values_report_the_offending_expression_in_each_applicable_mode() {
    use codes::*;
    let declarations =
        "struct Pair { x: u8, y: u8 } enum Kind { One } const P: Pair = Pair { x: 1, y: 2 };";
    // Every ill-typed projection is nested in a larger expression. Pin both
    // the diagnosis and its location so a parse failure or a result mismatch
    // on the enclosing item cannot satisfy the test.
    for (expression, code) in [
        ("P.missing", UNKNOWN_MEMBER),
        ("P.x.len()", BAD_PROJECTION),
        ("P.y[0]", BAD_PROJECTION),
        ("Pair { x: 1 }.y", BAD_STRUCT_LITERAL),
        ("Pair { x: 1, x: 2, y: 0 }.x", BAD_STRUCT_LITERAL),
        ("Kind { x: 2 }.x", WRONG_KIND),
        ("P.x.invalid", BAD_PROJECTION),
    ] {
        for wrapper in [
            "const BAD: u8 = $;",
            "spec fn bad() -> u8 { $ }",
            "fn bad() -> u8 { $ }",
        ] {
            let source = format!(
                "{declarations}\n{}\nfn main() {{}}",
                wrapper.replace('$', expression)
            );
            let errors = check(&[("src/main.mkt", &source)]).unwrap_err();
            let start = source.find(expression).unwrap();
            let stop = start + expression.len();
            assert!(
                errors.iter().any(|d| d.code == code
                    && d.span.lo as usize >= start
                    && d.span.hi as usize <= stop),
                "expected {code} in {expression} ({wrapper}): {errors:?}"
            );
        }
    }
}

#[test]
fn executable_and_constant_words_share_operand_and_cast_restrictions() {
    use codes::*;
    let prelude = "struct Cell { n: u8 } const CELL: Cell = Cell { n: 3 };";
    for (expr, code) in [
        ("-(CELL.n)", BAD_OPERANDS),
        ("!CELL", BAD_OPERANDS),
        ("1u8 + 2u16", BAD_OPERANDS),
        ("1u8 == 2u16", BAD_OPERANDS),
        ("true + false", BAD_OPERANDS),
        ("false < true", BAD_OPERANDS),
        ("CELL == CELL", EQ_NOT_COPY),
        ("true << 1u32", BAD_OPERANDS),
        ("true as u8", BAD_CAST),
        ("1u8 as bool", BAD_CAST),
        ("256u8", LITERAL_RANGE),
        ("-129i8", LITERAL_RANGE),
        ("Some(CELL)", BAD_TYPE_POSITION),
    ] {
        for item in [
            format!("const BAD: u8 = {expr};"),
            format!("fn f() {{ let bad = {expr}; }}"),
        ] {
            reject(&format!("{prelude} {item} fn main() {{}}"), code);
        }
    }
}

#[test]
fn loan_conflicts_follow_writes_through_expressions_and_reborrows() {
    use codes::*;
    let prelude = r#"
        fn use_both(x: &mut u8, n: u8) { x = n; }
        fn observe(x: &u8, n: u8) -> u8 { x + n }
        fn set(x: &mut u8) -> u8 { x = 8; x }
        fn snapshot(ghost original: u8, n: u8) {}
    "#;
    // The borrow is live while evaluating the remaining argument, even
    // inside a mutually exclusive branch of that argument.
    for rhs in [
        "{ x = 4; 0 }",
        "if true { 1 } else { x = 4; 0 }",
        "match Some(1u8) { Some(v) => v, None => { x = 3; 0 } }",
        "{ while false decreases 0 { x = 1; } 0 }",
        "{ let changed = set(&mut x); changed }",
    ] {
        for call in [
            "use_both(&mut x, $);",
            "let n = observe(&x, $);",
            "snapshot(x, $);",
        ] {
            let source = format!(
                "{prelude} fn main() {{ let mut x = 1u8; {} }}",
                call.replace('$', rhs)
            );
            reject(&source, LOAN_CONFLICT);
            accept(
                &source
                    .replace("let mut x = 1u8;", "let mut x = 1u8; let mut y = 0u8;")
                    .replace(rhs, &rhs.replace("x =", "y =").replace("&mut x", "&mut y")),
            );
        }
    }
    for (call, code) in [
        ("use_both(&x, 1);", BAD_ARGUMENTS),
        ("use_both(&mut x, 1);", BORROW_NOT_WRITABLE),
        ("use_both(x, 1);", BAD_ARGUMENTS),
        ("use_both(&mut x);", BAD_ARGUMENTS),
        ("let n = observe(&x, &x);", BAD_ARGUMENTS),
    ] {
        reject(
            &format!("{prelude} fn main() {{ let x = 1u8; {call} }}"),
            code,
        );
    }
}

#[test]
fn names_and_contract_pairs_are_resolved_in_their_own_file_roles() {
    use codes::*;
    let main = "mod item; use item::read; fn main() -> u8 { read(4) }";
    let spec = "pub fn read(x: u8) -> u8 ensures result == x;";
    let implementation = "pub fn read(x: u8) -> u8 { x }";
    let package = |root: &str, s: &str, i: &str| {
        check(&[
            ("src/item.spec.mkt", s),
            ("src/item.mkt", i),
            ("src/main.mkt", root),
        ])
    };
    assert!(package(main, spec, implementation).is_ok());
    for (root, s, i, code) in [
        (main, spec, "", DECL_WITHOUT_BODY),
        (main, spec, "pub fn read(y: u8) -> u8 { y }", DECL_MISMATCH),
        (
            main,
            spec,
            "pub fn read(x: u16) -> u8 { x as u8 }",
            DECL_MISMATCH,
        ),
        (
            main,
            spec,
            "pub fn read(x: u8, y: u8) -> u8 { x }",
            DECL_MISMATCH,
        ),
        (
            main,
            spec,
            "pub fn read(x: u8) -> bool { true }",
            DECL_MISMATCH,
        ),
        (
            main,
            "pub fn read(x: u8) -> u8 ensures result == only_impl;",
            "const only_impl: u8 = 4; pub fn read(x:u8)->u8{x}",
            SPEC_FILE_REFERENCE,
        ),
        (
            "mod item; use missing::read; fn main() {}",
            spec,
            implementation,
            BAD_IMPORT,
        ),
        (
            "mod item; use item::absent; fn main() {}",
            spec,
            implementation,
            BAD_IMPORT,
        ),
        (
            "mod item; use item::read; use item::read; fn main() {}",
            spec,
            implementation,
            DUPLICATE_DEFINITION,
        ),
        (
            "mod item; mod item; fn main() {}",
            spec,
            implementation,
            DUPLICATE_MODULE,
        ),
        (
            "mod item; fn main() {}",
            spec,
            "mod nested; pub fn read(x:u8)->u8{x}",
            MOD_OUTSIDE_ROOT,
        ),
        (
            "mod item; fn main() {}",
            spec,
            "use main::main; pub fn read(x:u8)->u8{x}",
            PRIVATE_ITEM,
        ),
    ] {
        let d = package(root, s, i).unwrap_err();
        assert!(
            d.iter().any(|e| e.code == code),
            "expected {code}, got {d:?}"
        );
    }
}

#[test]
fn malformed_package_layout_is_rejected_before_unrelated_resolution() {
    use codes::*;
    let root = ("src/main.mkt", "fn main() {}");
    for (files, code) in [
        (vec![root, root], DUPLICATE_FILE),
        (vec![("src/main.spec.mkt", "")], NO_ROOT_MODULE),
        (vec![root, ("nested/extra.mkt", "")], MISPLACED_SOURCE),
        (vec![root, ("src/extra.proof.mkt", "")], ORPHAN_FILE),
        (vec![root, ("src/bad-name.mkt", "")], BAD_MODULE_NAME),
        (
            vec![
                ("src/main.mkt", "mod extra; fn main() {}"),
                ("src/extra.spec.mkt", ""),
            ],
            MISSING_MODULE_FILE,
        ),
    ] {
        let errors = check(&files).unwrap_err();
        assert!(
            errors.iter().any(|e| e.code == code),
            "{files:?}: expected {code}, got {errors:?}"
        );
    }
}

#[test]
fn source_positions_restrict_which_values_a_contract_may_read() {
    use codes::*;
    let prelude="fn ordinary(x: u8) -> u8 { x } spec fn positive(x: u8) -> bool { x > 0 } lemma rule(x: u8) {}";
    for (item, code) in [
        ("fn f(x:u8) requires old(x) == x {}", BAD_OLD),
        ("fn f(x:u8) { let y=x; assert old(y) == x; }", BAD_OLD),
        ("fn f(x:u8) ensures ordinary(x) == x {}", EXEC_IN_SPEC),
        ("fn f(x:u8) ensures rule(x) {}", LEMMA_OUTSIDE_PROOF),
        ("fn f(x:u8) { rule(x); }", LEMMA_OUTSIDE_PROOF),
        ("fn f(x:u8) { let y = positive(x); }", SPEC_IN_EXEC),
        ("fn f(x:u8) { ghost let y=x; let z = y; }", SPEC_IN_EXEC),
        ("type F = u8 where positive(self);", BAD_REFINEMENT),
        (
            "type F = u8 where forall |i in 0..1| self > i;",
            BAD_REFINEMENT,
        ),
        ("const F: u8 = ordinary(7);", NOT_CONSTANT),
        ("const F: u8 = { let x=7; x };", NOT_CONSTANT),
        (
            "const F: u8 = match Some(1u8) { Some(x) => x, None => 0 };",
            NOT_CONSTANT,
        ),
        ("fn f(a: &mut [u8]) { assert a[0] < true; }", BAD_OPERANDS),
        ("fn f(a: &[u8], b: &[u16]) { assert a == b; }", BAD_OPERANDS),
        ("fn f(a: &[u8]) { assert a == true; }", BAD_OPERANDS),
        ("fn f(x: u8) { assert positive(); }", BAD_ARGUMENTS),
        ("fn f(x: u8) { assert 256u8 == x; }", LITERAL_RANGE),
        ("fn f(x: u8) { assert x.len() == 0; }", BAD_PROJECTION),
        ("fn f(x: u8) { assert x[0] == 0; }", BAD_PROJECTION),
        ("fn f(x: u8) { assert x as bool; }", BAD_CAST),
        ("fn f(x: u8) { assert (x +% 1u16) == 3; }", TYPE_MISMATCH),
        (
            "spec fn f(n: int) -> bool { f(n - 1) }",
            RECURSION_WITHOUT_DECREASES,
        ),
        (
            "spec fn f(n: int) -> bool decreases n { n > 0 }",
            DECREASES_WITHOUT_RECURSION,
        ),
        (
            "spec fn f(n: int) -> bool requires f(n) decreases n { f(n - 1) }",
            BAD_SPEC_RECURSION,
        ),
        (
            "spec fn f(n: int) -> bool requires forall |j in 0..n| j < n decreases n { f(n - 1) }",
            BAD_SPEC_RECURSION,
        ),
    ] {
        reject(&format!("{prelude}\n{item}\nfn main() {{}}"), code);
    }
}

#[test]
fn invalid_signatures_and_cycles_are_reported_before_body_execution() {
    use codes::*;
    for (source, code) in [
        ("fn main(x:u8) {}", BAD_MAIN),
        ("fn main() -> bool { true }", BAD_MAIN),
        ("fn main() requires true {}", BAD_MAIN),
        ("#[test] fn main() {}", BAD_MAIN),
        ("#[test] fn t(x:u8) {} fn main() {}", BAD_TEST),
        ("#[test] fn t() -> u8 { 1 } fn main() {}", BAD_TEST),
        ("#[test] fn t() requires true {} fn main() {}", BAD_TEST),
        ("type A = B; type B = A; fn main() {}", TYPE_CYCLE),
        ("struct A { b:B } struct B { a:A } fn main() {}", TYPE_CYCLE),
        (
            "type Digit = u8 where self < MAX; const MAX: Digit = 5; fn main() {}",
            TYPE_CYCLE,
        ),
        ("type Buffer = [u8; 65536]; fn main() {}", BAD_ARRAY_LENGTH),
        ("struct A { x:u8, x:u16 } fn main() {}", DUPLICATE_MEMBER),
        ("enum A { X, X } fn main() {}", DUPLICATE_MEMBER),
        ("fn f(x:u8, x:u16) {} fn main() {}", DUPLICATE_MEMBER),
        (
            "struct S { n:u8 } #[derive(Copy)] struct T { value:S } fn main() {}",
            BAD_DERIVE_COPY,
        ),
        ("fn f(x:int) {} fn main() {}", BAD_TYPE_POSITION),
        (
            "type S = Seq<u8>; fn f(x:S) {} fn main() {}",
            BAD_TYPE_POSITION,
        ),
        (
            "fn f(x:u8) -> u8 { if x == 0 { return 0; }; } fn main() {}",
            MISSING_RETURN,
        ),
        ("fn f() { f(); } fn main() {}", RECURSION_WITHOUT_DECREASES),
        (
            "fn f() decreases 1 {} fn main() {}",
            DECREASES_WITHOUT_RECURSION,
        ),
        ("fn main() { while true {} }", LOOP_WITHOUT_DECREASES),
    ] {
        reject(source, code);
    }
}
