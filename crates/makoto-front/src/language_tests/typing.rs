//! The same source forms have different name, effect and inference rules in
//! executable, specification and constant contexts.
use super::*;
use codes::*;

#[test]
fn integer_patterns_cover_signed_bounds_and_distinguish_math_domains() {
    let source = r#"
        const KEY: i8 = i8::MIN;
        const BYTE: u8 = match KEY { -128i8 => 8, 127 => 7, _ => 1 };
        const FLAG: bool = match !false { false => false, true => BYTE != 0 };
        spec fn sign(n:int) -> int { match n { -128 => 8, 127 => 7, _ => 1 } }
        spec fn positive(n:nat) -> bool { match n { 0 => false, _ => true } }
        fn classify(n:i8) -> u8 ensures result == sign(n as int) {
            match n { -128 => 8, 127i8 => 7, _ => 1 }
        }
        fn main() -> u8 {
            let first=classify(KEY); let last=classify(i8::MAX); let middle=classify(0);
            assert first == BYTE && FLAG && !positive(0) && positive(1);
            first + last + middle
        }
    "#;
    execute(source, 16);
    rejected_items(
        "struct S {} enum E { A }",
        &[
            ("fn f(n:u8) { match n {} }", NON_EXHAUSTIVE),
            ("fn f(n:S) { match n { _ => () } }", BAD_PATTERN),
            ("fn f(n:E) { match n { S::A => () } }", BAD_PATTERN),
            ("fn f(n:u8) { match n { 1u16 => (), _ => () } }", BAD_PATTERN),
            ("fn f(n:u8) { match n { -1 => (), _ => () } }", LITERAL_RANGE),
            ("fn f(n:i8) { match n { 128 => (), _ => () } }", LITERAL_RANGE),
            ("fn f(n:u8) { match n { Some(_) => (), _ => () } }", BAD_PATTERN),
            ("fn f(n:u8) { match n { None => (), _ => () } }", BAD_PATTERN),
            ("fn f(n:u8) { match n { E::A => (), _ => () } }", BAD_PATTERN),
            ("fn f(n:bool) { match n { 1 => (), _ => () } }", BAD_PATTERN),
            ("spec fn f(n:nat) -> int { match n { -1 => 0, _ => 1 } }", LITERAL_RANGE),
            ("spec fn f(n:int) -> int { match n { 1u8 => 0, _ => 1 } }", BAD_PATTERN),
        ],
    );
}

#[test]
fn all_byte_patterns_are_exhaustive_but_the_last_one_matters() {
    let arms = (0..=255).map(|n| format!("{n} => {n},")).collect::<String>();
    let source = format!("fn id(x:u8)->u8 {{ match x {{ {arms} }} }} fn main()->u8 {{ id(255) }}");
    execute(&source, 255);
    reject(&source.replace("255 => 255,", ""), NON_EXHAUSTIVE);
    reject(&source.replace("255 => 255,", "255 => 255, _ => 0,"), BAD_PATTERN);
    reject(&source.replace("255 => 255,", "0u8 => 255,"), BAD_PATTERN);
}

#[test]
fn writes_moves_and_reborrows_preserve_the_root_permissions() {
    let prelude = r#"
        struct Cell { n:u8 }
        struct Outer { c:Cell }
        const N:u8=1;
        fn write(x:&mut u8)->u8 { x=1; x }
        fn read(x:&u8) -> u8 { x }
        fn take(x:Cell) {}
        fn observe(ghost x:int) {}
    "#;
    rejected_items(
        prelude,
        &[
            ("fn f(){ N=0; }", NOT_WRITABLE),
            ("fn f(x:u8){ x=0; }", NOT_WRITABLE),
            ("fn f(x:&u8){ x=0; }", NOT_WRITABLE),
            ("fn f(){ let x=1u8; x=0; }", NOT_WRITABLE),
            ("fn f(x:&mut [u8]){ x=[1u8]; }", NOT_WRITABLE),
            ("fn f(ghost x:u8){ x=0; }", SPEC_IN_EXEC),
            ("fn f(ghost x:u8){ let n=read(&x); }", SPEC_IN_EXEC),
            ("fn f(x:u8){ observe(&x); }", BAD_ARGUMENTS),
            ("fn f(x:&u8){ let n=write(&mut x); }", BORROW_NOT_WRITABLE),
            ("fn f(x:u8){ let n=write(&mut x); }", BORROW_NOT_WRITABLE),
            ("fn f(x:&mut u16){ let n=write(&mut x); }", LOAN_TYPE),
            ("fn f(x:&mut u8)->u8{ 1 + write(&mut x) }", MUT_CALL_POSITION),
            ("fn f(x:&Cell){ take(x); }", MOVE_OUT_OF_PLACE),
            ("fn f(x:Outer){ take(x.c); }", MOVE_OUT_OF_PLACE),
            ("fn f(x:Cell){ take(x); take(x); }", USE_AFTER_MOVE),
            ("fn f(x:&mut [u8]){ x[0].n=1; }", BAD_PROJECTION),
            ("fn f(x:&mut [u8]){ x[0][0]=1; }", BAD_PROJECTION),
            ("fn f(x:&mut Cell){ x+=1; }", BAD_OPERANDS),
            ("fn f(x:&mut bool){ x<<=1u32; }", BAD_OPERANDS),
            ("fn f(x:&mut u8){ x+=1u16; }", BAD_OPERANDS),
        ],
    );
}

#[test]
fn executable_values_and_intrinsics_require_the_right_context() {
    rejected_items(
        "struct S {} const N:u8=1; lemma rule() {}",
        &[
            ("fn f(){ let n=None; }", CANNOT_INFER),
            ("fn f(){ let n=[]; }", CANNOT_INFER),
            ("fn f(){ let n=[S {}]; }", BAD_TYPE_POSITION),
            ("fn f(){ let n=[S {}; 2]; }", BAD_TYPE_POSITION),
            ("fn f(){ let n=S; }", WRONG_KIND),
            ("fn f(){ let n=f; }", WRONG_KIND),
            ("fn f(){ let n=rule; }", WRONG_KIND),
            ("fn f(){ N(); }", WRONG_KIND),
            ("fn f(){ let n=N {}; }", WRONG_KIND),
            ("fn f(){ let n=1u8 << 1u8; }", BAD_OPERANDS),
            ("fn f(){ if true { 1 } else { 2 } let x=0; }", UNIT_EXPECTED),
            ("fn f(){ while false decreases 0 { 1 } }", UNIT_EXPECTED),
            ("fn f()->u8{ return; }", MISSING_RETURN),
            ("fn f() uses io { print_str(1); }", BAD_ARGUMENTS),
            ("fn f() uses io { println(1); }", BAD_ARGUMENTS),
            ("fn f(n:u64) uses io { print_uint(&n); }", BAD_ARGUMENTS),
            ("fn f() uses io { let n=os_read(1,&mut scratch_bytes(8),0,8); }", BAD_ARGUMENTS),
        ],
    );
}

#[test]
fn specifications_distinguish_untyped_numbers_machine_operations_and_ghost_parameters() {
    rejected_items(
        "struct S {} const N:u8=1;",
        &[
            ("spec fn f(ghost n:int)->int { n }", BAD_TYPE_POSITION),
            ("spec fn f(n:int,n:int)->int { n }", DUPLICATE_MEMBER),
            ("fn f(n:&[S]) {}", BAD_TYPE_POSITION),
            ("fn f() ensures result == () {}", BAD_RESULT),
            ("fn f(){ assert Seq::empty() == Seq::empty(); }", CANNOT_INFER),
            ("fn f(){ assert None == None; }", CANNOT_INFER),
            ("fn f(){ assert [] == []; }", CANNOT_INFER),
            ("fn f(){ assert (N as% int) == 1; }", SPEC_MACHINE_CAST),
            ("fn f(){ assert (true as u8) == 1; }", BAD_CAST),
            ("fn f(){ assert Some(S {}) == None; }", BAD_TYPE_POSITION),
            ("fn f(){ assert [S {}; 2].len() == 2; }", BAD_TYPE_POSITION),
            ("fn f(){ assert S == 0; }", WRONG_KIND),
            ("fn f(){ assert N() == 0; }", WRONG_KIND),
            ("fn f(){ assert N {} == 0; }", WRONG_KIND),
            ("fn f(){ assert (1 +% 2) == 3; }", BAD_OPERANDS),
            ("fn f(ghost x:int){ assert (x +% x) == 3; }", BAD_OPERANDS),
            ("spec fn f(n:int)->int decreases f(n) { f(n-1) }", BAD_SPEC_RECURSION),
            ("spec fn f(n:int)->int decreases n { f(f(n-1)) }", BAD_SPEC_RECURSION),
            ("lemma f(n:int) { f(n); }", RECURSION_WITHOUT_DECREASES),
            ("lemma f(n:int) decreases n {}", DECREASES_WITHOUT_RECURSION),
            ("fn f(n:u8) {} example f(0) == ();", BAD_EXAMPLE),
            ("fn f(n:u8) {} example f(0) admits ();", BAD_EXAMPLE),
            ("fn f(n:u8) {} example f(0 => 1);", BAD_EXAMPLE),
            ("fn f(n:&[u8]) {} example f(true);", TYPE_MISMATCH),
            ("fn f(n:u8) {} example f();", BAD_EXAMPLE),
        ],
    );
}

#[test]
fn constants_cannot_escape_name_kind_or_evaluation_rules() {
    rejected_items(
        "enum E { A } struct S {} fn identity(x:u8)->u8{x} const N:u8=1;",
        &[
            ("const X:u8=Y; const Y:u8=X;", TYPE_CYCLE),
            ("const X:u8=identity;", NOT_CONSTANT),
            ("const X:u8=S::A;", WRONG_KIND),
            ("const X:u8=N::A;", WRONG_KIND),
            ("const X:E=E::Missing;", UNKNOWN_MEMBER),
            ("const X:u8=N {};", WRONG_KIND),
            ("const X:S=S { n:1 };", BAD_STRUCT_LITERAL),
            ("const X:bool=None==None;", CANNOT_INFER),
            ("const X:bool=[]==[];", CANNOT_INFER),
            ("const X:u8=if true { 1 };", UNIT_EXPECTED),
            ("const X:u8=unreachable;", CONST_DOMAIN),
            ("const X:bool=-true;", BAD_OPERANDS),
        ],
    );
}

#[test]
fn dead_subexpressions_are_diagnosed_even_inside_operand_lists() {
    for expr in [
        "(unreachable + 1u8)",
        "(unreachable == 1u8)",
        "(unreachable << 1u32)",
        "[unreachable,1u8]",
        "pair(unreachable,1u8)",
        "if unreachable { 1 } else { 2 }",
        "match unreachable { _ => 1 }",
        "{ return; 1u8 }",
    ] {
        reject(&format!("fn pair(a:u8,b:u8){{}} fn main(){{ let x={expr}; }}"), UNREACHABLE_CODE);
    }
}

#[test]
fn diverging_array_operands_cannot_hide_later_source() {
    for profile in [LanguageProfile::V0_1, LanguageProfile::V0_2] {
        let check = |body: &str| {
            let src = format!("fn main() {{ {body} }}");
            check_linked_package_as(profile, &[("src/main.mkt", src.as_bytes())], &Options::default(), &[])
        };
        for (body, code, at) in [
            ("let z = ({ return; })[{ assume true; 0usize }];", UNREACHABLE_CODE, "{ assume"),
            ("let a = [0u8; 2]; let z = a[{ return; }][{ assume true; 0usize }];", UNREACHABLE_CODE, "{ assume"),
            ("let mut a = [0u8; 2]; a[{ return; }][{ assume true; 0usize }] = 0u8;", UNREACHABLE_CODE, "{ assume"),
            ("let z = [{ return; }; { assume true; 2 }];", NOT_CONSTANT, "assume"),
            ("let z: [u8; 2] = [{ return; }; { assume true; 2 }];", NOT_CONSTANT, "assume"),
            ("let z = [{ return; }; 99999usize];", BAD_ARRAY_LENGTH, "99999usize"),
        ] {
            let Err(ds) = check(body) else { panic!("accepted {body}") };
            let offset = "fn main() { ".len() + body.find(at).unwrap();
            assert!(ds.iter().any(|d| d.code == code && d.span.lo as usize == offset), "{body}: {ds:?}");
        }
        // There is no subsequent operand to evaluate in either of these forms.
        check("let a = [0u8; 2]; let z = a[{ return; }];").unwrap();
        check("let z: [u8; 2] = [{ return; }; 2];").unwrap();
        check("let z = [{ return; }; 0];").unwrap();
    }
}

#[test]
fn moves_affect_current_spec_reads_but_preserve_entry_snapshots() {
    let schema = "struct Cell { n:u8 } fn consume(x:Cell) {}";
    let source =
        format!("{schema} fn f(x:Cell) {{ consume(x); assert old(x.n)==1; }} fn main(){{ f(Cell {{ n:1 }}); }}");
    execute(&source, 0);
    reject(&source.replace("old(x.n)", "x.n"), USE_AFTER_MOVE);
    rejected_items(
        schema,
        &[
            ("fn f(x:Cell){ consume(x); while false invariant x.n==1 decreases 0 {} }", CLAUSE_UNINIT),
            ("fn f(x:Cell){ while true decreases 1 { consume(x); } }", USE_AFTER_MOVE),
            ("fn f(x:Cell){ consume(x); ghost let n:u8=x.n; }", USE_AFTER_MOVE),
            ("fn f(){ while false invariant missing decreases 0 {} }", UNKNOWN_NAME),
            ("fn f(){ while false decreases missing {} }", UNKNOWN_NAME),
            ("fn f(){ ghost let x:u8=missing; }", UNKNOWN_NAME),
            ("fn f(){ let n=unknown; }", UNKNOWN_NAME),
            ("fn f(){ let n=match true { true=>unknown, false=>0 }; }", UNKNOWN_NAME),
            ("fn f(x:&mut [u32]){} fn g() uses io { f(&mut scratch_bytes(8)); }", BAD_ARGUMENTS),
        ],
    );
}
