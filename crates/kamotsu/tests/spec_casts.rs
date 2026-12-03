//! Machine casts in contracts must agree in the interpreter and the proof obligations.
use makoto_front::{check_package, Options};
use makoto_interp::Interpreter;
use ukehi::{enumerate, Class};

fn check(contract: &str) -> makoto_core::Program {
    let spec = format!("pub fn low(x: u64) -> i8\n    ensures {contract};\n\nexample low(255) == -1;\n");
    check_package(
        &[
            ("src/main.mkt", b"mod m;\nfn main() {}\n"),
            ("src/m.mkt", b"pub fn low(x: u64) -> i8 { x as% i8 }\n"),
            ("src/m.spec.mkt", spec.as_bytes()),
        ],
        &Options { package: "casts".into(), granted: None },
    )
    .unwrap()
    .program
}

#[test]
fn wrapping_is_total_even_outside_host_integer_range() {
    let p = check("result == (x as% i8) && result == (((u64::MAX + 1) * (u64::MAX + 1) + x) as% i8) && ((-257) as% u8) == 255");
    let reports = Interpreter::new(&p).unwrap().run_examples(&mut Vec::new()).unwrap();
    assert!(reports.examples[0].passed(), "{reports:?}");
    assert!(!enumerate(&p).unwrap().list.iter().any(|o| o.class == Class::SpecWf));
}

#[test]
fn checked_cast_has_a_path_sensitive_domain_obligation() {
    for (guard, expected) in [("x < 128", true), ("x < 256", false)] {
        let p = check(&format!("if {guard} {{ result == (x as i8) }} else {{ result == (x as% i8) }}"));
        let reports = Interpreter::new(&p).unwrap().run_examples(&mut Vec::new()).unwrap();
        assert_eq!(reports.examples[0].passed(), expected, "{reports:?}");
        let obligations = enumerate(&p).unwrap();
        assert!(obligations.list.iter().any(|o| o.class == Class::SpecWf && o.description.contains("representable")));
    }
}
