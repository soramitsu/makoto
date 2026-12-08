//! Compile constants through the public front end and observe their values at use sites.
use crate::{check_package, codes, Options};
use makoto_interp::Interpreter;

#[test]
fn imported_aggregate_constants_keep_field_order_and_select_only_the_live_arm() {
    let tables = r#"
        pub struct Table { pub tag: u8, pub bytes: [u8; 3] }
        pub const TABLE: Table = Table { bytes: b"ABC", tag: 2 };
        pub const LAST: usize = TABLE.bytes.len() - 1;
        pub const PICKED: Option<u8> = Some(TABLE.bytes[LAST]);
        pub const EMPTY: Option<u8> = None;
        pub const FALLBACK: [u8; 3] = [TABLE.tag; 3];
    "#;
    let main = r#"
        mod tables;
        use tables::TABLE;
        use tables::FALLBACK;
        use tables::PICKED;
        use tables::EMPTY;
        const TAG: u8 = match PICKED { Some(_) => TABLE.tag, None => 1u8 / 0u8 };
        const VALUE: u8 = match EMPTY {
            None => if TAG == 2 { TABLE.bytes[1] } else { 1u8 / 0u8 },
            Some(_) => 1u8 / 0u8,
        };
        fn main() -> u8 {
            let table = TABLE;
            let mut copied = FALLBACK;
            copied[0] = 40;
            let chosen = match PICKED { Some(x) => x, None => 0 };
            assert table.bytes[0] == 65 && table.tag == 2;
            assert chosen == 67 && VALUE == 66;
            assert copied[0] == 40 && FALLBACK[0] == 2;
            VALUE
        }
    "#;
    let checked = check_package(
        &[
            ("src/main.mkt", main.as_bytes()),
            ("src/tables.mkt", tables.as_bytes()),
        ],
        &Options::default(),
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    let result = Interpreter::new(&checked.program)
        .unwrap()
        .run_entry(&mut Vec::new())
        .unwrap();
    assert!(result.run.contracts_ok(), "{:?}", result.run.violations);
    assert_eq!(result.exit_status, Some(66));
}

#[test]
fn a_dead_constant_arm_suppresses_domain_faults_but_still_checks_its_type() {
    for (expression, code, detail) in [
        (
            "if true { 1u8 / 0u8 } else { 2 }",
            codes::CONST_DOMAIN,
            "division by zero",
        ),
        ("if false { true } else { 2 }", codes::TYPE_MISMATCH, "bool"),
        (
            "match Some(1u8) { Some(_) => 255u8 + 1, None => 0 }",
            codes::CONST_DOMAIN,
            "overflow",
        ),
        (
            "match Some(1u8) { Some(_) => 0, None => true }",
            codes::TYPE_MISMATCH,
            "bool",
        ),
        (
            "if false { Pair { left: 1 }.left } else { 2 }",
            codes::BAD_STRUCT_LITERAL,
            "missing field",
        ),
        (
            "if false { Pair { left: 1, left: 2 }.left } else { 2 }",
            codes::BAD_STRUCT_LITERAL,
            "given twice",
        ),
        (
            "if false { (1u8).left } else { 2 }",
            codes::BAD_PROJECTION,
            "no field",
        ),
        (
            "if true { [5u8; 2][2] } else { 0 }",
            codes::CONST_DOMAIN,
            "index",
        ),
    ] {
        let source = format!(
            "struct Pair {{ left: u8, right: u8 }}\nconst C: u8 = {expression};\nfn main() {{}}"
        );
        let Err(diagnostics) =
            check_package(&[("src/main.mkt", source.as_bytes())], &Options::default())
        else {
            panic!("accepted invalid constant: {expression}");
        };
        assert!(
            diagnostics
                .iter()
                .any(|d| d.code == code && d.message.contains(detail)),
            "{expression}: expected {code} containing {detail:?}, got {diagnostics:?}"
        );
    }
}
