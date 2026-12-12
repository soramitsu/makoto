//! Decimal scaling and the two distinct failure paths at the u128 boundary.
use makoto_core::{FnId, IntTy, QName, TypeDef};
use makoto_interp::{Interpreter, Outcome, Value};
use std::path::Path;

fn input(text: &str) -> Value {
    Value::Array(
        text.bytes()
            .map(|b| Value::int(b.into(), IntTy::U8))
            .collect(),
    )
}

#[test]
fn amount_checks_the_integer_prefix_and_the_final_cents() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/0.2/amount");
    let pkg = kamotsu::load(&path).unwrap();
    let p = pkg.program();
    let function = |name: &str| {
        let q = QName::new("amount", name);
        FnId(p.fns.iter().position(|f| f.name == q).unwrap() as u32)
    };
    let parse = function("parse");
    let format = function("format");
    let interp = Interpreter::new(p).unwrap();
    let units = u128::MAX / 100;
    let cents = u128::MAX % 100;
    let cases = [
        ("0.01".to_string(), Some(1)),
        ("0.9".to_string(), Some(90)),
        ("0.99".to_string(), Some(99)),
        (units.to_string(), Some(units * 100)),
        (format!("{units}.{cents:02}"), Some(u128::MAX)),
        (format!("{units}.{:02}", cents + 1), None),
        ((units + 1).to_string(), None),
        (format!("{units}0"), None),
    ];
    for (text, expected) in cases {
        let run = interp
            .run_function(parse, &[input(&text)], &[], &mut std::io::sink())
            .unwrap();
        assert!(
            run.contracts_ok() && run.unknown.is_empty(),
            "{text}: {run:?}"
        );
        let Outcome::Returned(Value::Variant(_, tag, fields)) = &run.outcome else {
            panic!("{text}: {run:?}");
        };
        match expected {
            Some(value) => {
                assert_eq!(*tag, 0, "{text}");
                assert_eq!(
                    fields.as_slice(),
                    &[Value::int_big(value.into(), IntTy::U128)],
                    "{text}"
                );
            }
            None => {
                assert_eq!(*tag, 1, "{text}");
                let [Value::Enum(id, variant)] = fields.as_slice() else {
                    panic!("{text}: {fields:?}")
                };
                let TypeDef::Enum(error) = p.ty(*id) else {
                    panic!("{text}: {fields:?}")
                };
                assert_eq!(error.variants[*variant as usize], "Overflow", "{text}");
            }
        }
    }
    // Exercise both capacity alternatives and the suffix frame.
    for (value, extra) in [(1u128, 0), (u128::MAX, 0), (u128::MAX, 1)] {
        let canonical = format!("{}.{:02}", value / 100, value % 100);
        let buffer = input(&"#".repeat(canonical.len() + extra));
        let args = [Value::int_big(value.into(), IntTy::U128), buffer];
        let run = interp
            .run_function(format, &args, &[], &mut std::io::sink())
            .unwrap();
        assert!(
            run.contracts_ok() && run.unknown.is_empty(),
            "{canonical}: {run:?}"
        );
        assert_eq!(
            run.outcome,
            Outcome::Returned(Value::int(canonical.len() as i128, IntTy::Usize))
        );
        assert_eq!(
            run.referents[1],
            Some(input(&(canonical + &"#".repeat(extra))))
        );
    }
}
