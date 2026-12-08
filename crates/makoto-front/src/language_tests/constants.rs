use super::*;

#[test]
fn folded_machine_operations_equal_runtime_results_and_mathematical_assertions() {
    // Give both evaluators the same signed or unsigned operands. The independent
    // literal result catches a shared mistake in how they interpret the operation.
    for (ty, a, b, expression, expected) in [
        ("u8", "250", "9", "a +% b", "3"),
        ("u8", "1", "3", "a -% b", "254"),
        ("i8", "-100", "3", "a *% b", "-44"),
        ("i8", "-7", "3", "a / b", "-2"),
        ("i8", "-7", "3", "a % b", "-1"),
        ("u8", "10", "12", "(a ^ b) | (a & b)", "14"),
        ("i8", "-128", "0", "!a + b", "127"),
        ("i8", "-5", "1", "-a - b", "4"),
        ("u8", "128", "1", "a <<% 1u32", "0"),
        ("i8", "-8", "0", "a >> 2u32", "-2"),
        ("u8", "1", "2", "a << 7u32", "128"),
        ("u8", "250", "2", "((a as% i8) as% u8) / b", "125"),
        (
            "u8",
            "250",
            "2",
            "((a as u16) * (b as u16) / 4u16) as u8",
            "125",
        ),
    ] {
        let source = format!(
            "const a: {ty} = {a}; const b: {ty} = {b};
            const ANSWER: {ty} = {expression};
            fn compute(a: {ty}, b: {ty}) -> {ty} {{ {expression} }}
            fn main() -> u8 {{
                let actual = compute(a,b);
                assert actual == {expected} && ANSWER == {expected};
                if actual == ANSWER {{ 0 }} else {{ 1 }}
            }}"
        );
        execute(&source, 0);
    }
}

#[test]
fn folded_match_and_refinement_keep_the_same_values_in_specs_and_code() {
    let source = r#"
        type Digit = u8 where self <= 9;
        #[derive(Copy)]
        struct Reading { sign: bool, digit: Digit }
        enum Tag { First, Last }
        const KIND: Tag = Tag::Last;
        const CHOICE: Option<Reading> = Some(Reading { digit: 9, sign: false });
        const VALUE: Digit = match CHOICE {
            Some(_) => 9,
            None => 0,
        };
        const PAIR: [Digit; 2] = [1, VALUE];
        const INDEX: usize = match KIND { Tag::First => 0, Tag::Last => 1 };
        const VALID: bool = (PAIR[0] < PAIR[INDEX] && VALUE >= 9) || false;
        spec fn magnitude(r: Option<Reading>) -> int {
            match r { Some(v) => if v.sign { 0 } else { v.digit as int }, None => 0 }
        }
        fn digit(r: Option<Reading>) -> Digit
            ensures result == magnitude(r)
        {
            match r { None => 0, Some(v) => if v.sign { 0 } else { v.digit } }
        }
        fn main() -> u8 {
            let v = digit(CHOICE);
            let zero = digit(None);
            let negative = digit(Some(Reading { sign: true, digit: 9 }));
            assert VALID && v == PAIR[INDEX] && zero == 0 && negative == 0;
            v
        }
    "#;
    let listing = execute(source, 9);
    for fragment in [
        "main::Digit",
        "main::Reading",
        "main::Tag::Last",
        "switch ",
        "Some(",
        "refinement",
    ] {
        assert!(
            listing.contains(fragment),
            "missing {fragment} in {listing}"
        );
    }
    reject(
        &source.replace("digit: 9, sign: false", "digit: 10, sign: false"),
        codes::CONST_REFINEMENT,
    );
    reject(
        &source.replace("Tag::Last => 1", "Tag::First => 1"),
        codes::BAD_PATTERN,
    );
    reject(
        &source.replace(
            "Some(v) => if v.sign { 0 } else { v.digit as int }, None => 0",
            "None => 0",
        ),
        codes::NON_EXHAUSTIVE,
    );
}

#[test]
fn only_evaluated_constant_paths_report_domain_errors() {
    for expression in [
        "255u8 + 1",
        "0u8 - 1",
        "64u8 * 4",
        "-(-128i8)",
        "1i8 % 0",
        "(-128i8) / (-1i8)",
        "1u8 <<% 8u32",
        "1u8 >> 8u32",
        "128u8 << 1u32",
        "256u16 as u8",
        "(-1i8) as u8",
    ] {
        let ty = if expression.contains("i8") && !expression.contains("as u8") {
            "i8"
        } else {
            "u8"
        };
        let package=format!("const V: {ty} = if false {{ {expression} }} else {{ 7 }}; fn main() -> u8 {{ V as u8 }}");
        execute(&package, 7);
        reject(&package.replace("if false", "if true"), codes::CONST_DOMAIN);
    }
}

#[test]
fn assignment_captures_both_index_and_old_value_before_the_rhs_changes_them() {
    let source = r#"
        fn combine(first: u8, second: u8) -> u8 { first + second }
        fn main() -> u8 {
            let mut i: usize = 0;
            let mut a = [10u8, 9];
            a[i] += {
                i = 1;
                a[0] = 99;
                combine(a[i], if i == 1 { a[1] = 4; 1 } else { 0 })
            };
            assert a[0] == 20 && a[1] == 4;
            a[0]
        }
    "#;
    execute(source, 20);
    let bad = accept(&source.replace("usize = 0", "usize = 2"));
    let run = Interpreter::new(&bad.program)
        .unwrap()
        .run_entry(&mut io::sink())
        .unwrap();
    let makoto_interp::Outcome::Fault(fault) = run.run.outcome else {
        panic!("missing bounds fault")
    };
    assert_eq!(fault.class, makoto_interp::FaultClass::Bounds);
    assert_eq!(
        bad.source_map
            .file(fault.span.file)
            .unwrap()
            .line_col(fault.span.lo)
            .line,
        6
    );
}

#[test]
fn streaming_bytes_reuse_the_live_workspace_budget_between_calls() {
    use makoto_interp::{Limits, Outcome, ResourceLimit};
    let source = r#"
        fn consume(buf: &mut [u8]) -> u8 uses io {
            assert buf.len() == 4 && buf[3] == 0;
            match read_byte() {
                Some(byte) => { buf[3] = byte; print_uint(buf[3] as u64); println(); buf[3] },
                None => { print_str("end"); buf[3] },
            }
        }
        fn main() -> u8 uses io {
            let first = consume(&mut scratch_bytes(2 + 2));
            let second = consume(&mut scratch_bytes(4));
            let last = consume(&mut scratch_bytes(4));
            first | second | last
        }
    "#;
    let front = accept(source);
    let denied = check_capabilities(&front, &BTreeSet::new());
    assert!(denied.iter().any(|d| d.code == codes::CAPABILITY_DENIED));
    assert!(check_capabilities(&front, &BTreeSet::from([Effect::Io])).is_empty());
    let run = |budget, input: &mut &[u8], output: &mut Vec<u8>| {
        Interpreter::new(&front.program)
            .unwrap()
            .with_limits(Limits {
                max_workspace_bytes: budget,
                ..Limits::default()
            })
            .run_entry_with_io(input, output)
            .unwrap()
    };
    let mut input = &[0u8, 255][..];
    let mut output = Vec::new();
    let short = run(3, &mut input, &mut output);
    assert_eq!(
        short.run.outcome,
        Outcome::ResourceLimit(ResourceLimit::Workspace(3))
    );
    assert_eq!(input, [0, 255]);
    assert!(output.is_empty());
    let exact = run(4, &mut input, &mut output);
    assert_eq!(exact.exit_status, Some(255));
    assert!(exact.run.contracts_ok());
    assert_eq!(output, b"0\n255\nend");
    assert!(input.is_empty());
    for capacity in ["0", "67108865", "1, 1", "&first"] {
        reject(&source.replace("2 + 2", capacity), codes::BAD_ARGUMENTS);
    }
    reject(
        &source.replace("fn main() -> u8 uses io", "fn main() -> u8"),
        codes::EFFECT_NOT_DECLARED,
    );
}
