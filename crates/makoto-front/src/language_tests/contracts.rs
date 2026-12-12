use super::*;

#[test]
fn sealed_public_data_distinguishes_visible_and_hidden_changes() {
    let source = r#"
        #[derive(Copy)]
        pub struct Pair { pub first: u8, hidden: u8 }
        #[derive(Copy)]
        pub struct Token { pub id: u8 }
        pub enum Mode { Read, Write }
        pub type Alias = Pair;
        pub const DEFAULT: Option<Pair> = Some(Pair { first: 2, hidden: 3 });
        pub fn select(x: u8, y: u16) -> u8 { x }
        fn main() {}
    "#;
    let old = accept(source);
    let owners = BTreeMap::from([("main".into(), "pkg".into())]);
    let compare = |a: &str, b: &str| {
        let new = accept(&source.replace(a, b));
        surface::compare(&old.surface, &owners, &new.surface, &owners).unwrap()
    };
    let same = compare("first: 2, hidden: 3", "hidden: 3, first: 1 + 1");
    assert!(
        same.breaks.is_empty() && same.unknown.is_empty(),
        "{same:?}"
    );
    let hidden = compare("hidden: 3", "hidden: 4");
    assert!(hidden.breaks.is_empty(), "{hidden:?}");
    assert_eq!(hidden.unknown[0].finding.rule, "constant-value");
    for (a, b, rule) in [
        ("first: 2", "first: 3", "constant-value"),
        ("pub first", "first", "field-access/first"),
        ("Read, Write", "Read, Write, Append", "variants"),
        (
            "pub type Alias = Pair",
            "pub type Alias = u8",
            "alias-target",
        ),
        ("x: u8, y: u16", "y: u16, x: u8", "parameter-order"),
        ("pub fn select", "fn select", "public"),
        ("y: u16)", "y: &u16)", "parameter-mode/1"),
        ("y: u16)", "y: u8)", "parameter-type/1"),
        ("u8 { x }", "u16 { x as u16 }", "result-type"),
        ("u8 { x }", "u8 uses io { x }", "effects"),
        (
            "#[derive(Copy)]\n        pub struct Token",
            "pub struct Token",
            "copy",
        ),
    ] {
        let change = compare(a, b);
        assert!(
            change.breaks.iter().any(|d| d.rule == rule),
            "{a} => {b}: {change:?}"
        );
    }
    assert!(
        surface::compare(&old.surface, &BTreeMap::new(), &old.surface, &owners)
            .unwrap_err()
            .contains("lacks an owner")
    );
}

#[test]
fn ghost_snapshots_and_bounded_proofs_follow_the_selected_option_arm() {
    let source = r#"
        lemma agrees(x: int, y: int)
            requires x == y
            ensures y == x
        { assert x == y by arith; }

        fn replace(bytes: &mut [u8], value: Option<u8>, ghost expected: int)
            requires bytes.len() == 2
            ensures bytes[1] == old(bytes[1])
        {
            ghost let before = bytes;
            match value {
                Some(v) => { bytes[0] = v; },
                None => {},
            }
            proof {
                let snapshot = before.subrange(0, 1).concat(before.subrange(1, 2));
                match value {
                    Some(v) => {
                        agrees(v as int, expected);
                        assert bytes == snapshot.update(0, v);
                    },
                    None => {
                        assert bytes == snapshot;
                    },
                }
                if bytes[0] == 0 { assert expected == 0; }
                else { assert bytes[0] == expected by { assert expected > 0; }; }
            }
            assert forall |i in 0..2, j in 0..2| i == j && i > 0 ==> bytes[i] == before[j] by {
                assert i == 1;
                assert j == 1;
            };
        }
        fn main() -> u8 {
            let mut b = [0u8, 90];
            replace(&mut b, None, 0);
            replace(&mut b, Some(7), 7);
            b[0] + b[1]
        }
    "#;
    let listing = execute(source, 97);
    for part in [
        "lemma",
        "ghost",
        "subrange",
        "concat",
        "update",
        "forall",
        "main::agrees",
    ] {
        assert!(listing.contains(part), "missing {part} in {listing}");
    }
    // A different ghost argument cannot alter the executable bytes, but fails
    // the instantiated lemma premise and the assertion using its caller's value.
    let bad = accept(&source.replace("Some(7), 7", "Some(7), 6"));
    let result = Interpreter::new(&bad.program)
        .unwrap()
        .run_entry(&mut io::sink())
        .unwrap();
    assert_eq!(result.exit_status, Some(97));
    assert!(!result.run.contracts_ok());
    assert_eq!(
        result
            .run
            .violations
            .iter()
            .map(|v| v.id.class)
            .collect::<Vec<_>>(),
        [
            CheckClass::Precondition,
            CheckClass::Lemma,
            CheckClass::Assert
        ]
    );
    reject(
        &source.replace("agrees(v as int, expected)", "agrees(v as int)"),
        codes::BAD_ARGUMENTS,
    );
    reject(
        &source.replace("assert bytes == snapshot;", "assert v == 0;"),
        codes::UNKNOWN_NAME,
    );
}

#[test]
fn contract_examples_detect_wrong_poststates_even_when_the_result_matches() {
    let spec = r#"
        pub spec fn total(s: Seq<u8>) -> int decreases s.len() {
            if s.len() == 0 { 0 } else { s[0] + total(s.subrange(1,s.len())) }
        }
        pub fn swap(a: &mut [u8]) -> bool
            requires a.len() == 2
            ensures a == old(a).update(0,old(a[1])).update(1,old(a[0]))
            ensures total(a) == total(old(a))
            ensures result == (old(a[0]) != old(a[1]));
        example swap([4,9] => [9,4]) == true;
        example swap([4,9] => [4,9]) != true;
        example swap([5,5] => [5,5]) == false;
    "#;
    let implementation = r#"
        pub fn swap(a: &mut [u8]) -> bool {
            let old_first = a[0];
            a[0] = a[1];
            a[1] = old_first;
            a[0] != a[1]
        }
    "#;
    let main="mod data; use data::swap; fn main() -> u8 { let mut a = [4u8,9]; let changed = swap(&mut a); if changed { a[0] } else { 0 } }";
    let package = |s: &str, i: &str| {
        check(&[
            ("src/data.spec.mkt", s),
            ("src/main.mkt", main),
            ("src/data.mkt", i),
        ])
    };
    let run = |s: &str| {
        let o = package(s, implementation).unwrap();
        assert!(o.public_without_contract.is_empty());
        let interpreter = Interpreter::new(&o.program).unwrap();
        let examples = interpreter.run_examples(&mut io::sink()).unwrap();
        examples
            .examples
            .into_iter()
            .map(|e| e.passed())
            .collect::<Vec<_>>()
    };
    assert_eq!(run(spec), [true, true, true]);
    let explicit = spec.replace(") == true;", ") admits true;")
        .replace(") != true;", ") forbids true;")
        .replace(") == false;", ") admits false;");
    assert_eq!(run(&explicit), [true, true, true]);
    assert_eq!(run(&explicit.replace("forbids true", "admits true")), [true, false, true]);
    assert_eq!(
        run(&spec.replace("[4,9]) != true", "[4,9]) == true")),
        [true, false, true]
    );
    assert_eq!(
        run(&spec.replace("=> [9,4]", "=> [4]")),
        [false, true, true]
    );
    for (s, i, code) in [
        (
            spec.replace("[9,4]) == true", "[9,4])"),
            implementation.into(),
            codes::BAD_EXAMPLE,
        ),
        (
            spec.replace("[4,9] => [9,4]", "[4,9]"),
            implementation.into(),
            codes::BAD_EXAMPLE,
        ),
        (
            spec.replace("swap([5,5]", "total([5,5]"),
            implementation.into(),
            codes::BAD_EXAMPLE,
        ),
        (
            spec.into(),
            implementation.replace("pub fn", "fn"),
            codes::DECL_MISMATCH,
        ),
        (
            spec.into(),
            implementation.replace("a: &mut", "a: &"),
            codes::DECL_MISMATCH,
        ),
        (
            spec.into(),
            implementation.replace("bool {", "bool requires true {"),
            codes::IMPL_HAS_CLAUSES,
        ),
    ] {
        let diagnostics = package(&s, &i).unwrap_err();
        assert!(
            diagnostics.iter().any(|d| d.code == code),
            "expected {code}: {diagnostics:?}"
        );
    }
}

#[test]
fn refinement_instantiation_preserves_shadowed_binders_and_sequence_operations() {
    let source = r#"
        #[derive(Copy)]
        struct Cell { n: u8 }
        type Mark = u8 where {
            let c = Cell { n: self };
            let pair = [c.n; 2];
            let words = pair.subrange(0, 1).push(4).concat(pair.subrange(1, 2));
            let changed = words.update(0, 3);
            let picked = if self == 0 { None } else { Some(changed[2]) };
            match picked {
                Some(c) => changed.len() == 3 && changed[0] == 3 && changed[1] == 4 && c == self,
                None => false,
            }
        };
        const A: Mark = 7;
        const B: Mark = 9;
        fn choose(a: Mark, b: Mark) -> Mark {
            if a > b { a } else { b }
        }
        fn main() -> u8 {
            let answer = choose(A,B);
            assert answer == 9;
            answer
        }
    "#;
    let listing = execute(source, 9);
    assert!(listing.contains("main::Mark") && listing.contains("subrange"));
    for (a, b) in [
        ("Mark = 7", "Mark = 0"),
        ("update(0, 3)", "update(3, 3)"),
        ("subrange(1, 2)", "subrange(2, 1)"),
        ("Some(changed[2])", "Some(changed[3])"),
    ] {
        reject(&source.replace(a, b), codes::CONST_REFINEMENT);
    }
}

#[test]
fn machine_refinement_predicates_match_the_dynamic_checker_at_wraparound() {
    // The predicate is instantiated for the input and output, then checked
    // independently against the constant's value by the interpreter.
    for predicate in [
        "(self +% 1u8) == 0",
        "(self -% 1u8) == 254",
        "(self *% 2u8) == 254",
        "(self <<% 1u32) == 254",
        "(self >> 7u32) == 1",
        "((self & 1u8) << 7u32) == 128",
        "((self ^ 15u8) | 1u8) == 241",
        "(!self) == 0",
        "(self as% i8) == -1",
        "(self as u16) * 2 - 1 == 509",
        "(self == u8::MAX) <==> !(self < 255)",
        "self != 0 ==> (-10 / 3 < 0 && self % 2 > 0)",
    ] {
        let source = format!(
            "type End = u8 where {predicate};
            const VALUE: End = 255;
            fn echo(x: End) -> End {{ x }}
            fn main() -> u8 {{ echo(VALUE) }}"
        );
        execute(&source, 255);
        let inverted = source.replace(
            &format!("where {predicate}"),
            &format!("where !({predicate})"),
        );
        reject(&inverted, codes::CONST_REFINEMENT);
    }
}
