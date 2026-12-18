use super::*;

// The front end checks the declaration and its shape. Checking the pin
// against the executable closure belongs to the proof checker.
const PIN: &str = "sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const HEAD: &str = "pub fn pick(x: u8) -> u8;";
const BODY: &str = "pub fn pick(x: u8) -> u8 { x } fn main() {}";

fn check(spec: &str, body: &str) -> Result<FrontOutput, Diagnostics> {
    check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.spec.mkt", spec.as_bytes()), ("src/main.mkt", body.as_bytes())],
        &Options { package: "probe".into(), ..Options::default() },
        &[],
    )
}

#[test]
fn the_declaration_alone_supplies_the_pin() {
    let attr = format!(r#"#[contract_model("{PIN}")]"#);
    let inline = format!("{attr} {BODY}");
    let spec = format!("{attr} {HEAD}");
    for out in [check("", &inline).unwrap(), check(&spec, BODY).unwrap()] {
        let f = out.program.fns.iter().find(|f| f.name.name == "pick").unwrap();
        assert_eq!(f.contract_cases, [format!("model:{PIN}")]);
    }
    for decl in [HEAD, &spec, &format!(r#"#[contract_cases("(1) => (1)")] {HEAD}"#)] {
        let errors = check(decl, &inline).unwrap_err();
        assert!(errors.iter().any(|e| e.code == codes::IMPL_SIGNATURE_MISMATCH), "{errors:?}");
    }
    // A pure dependency may have a 0.1 manifest. Keep the pin for
    // Ukehi to check under the linked root's proof profile.
    let dep = check_package(&[("src/main.mkt", inline.as_bytes())], &Options::default()).unwrap();
    let pick = dep.program.fns.iter().find(|f| f.name.name == "pick").unwrap();
    assert_eq!(pick.contract_cases, [format!("model:{PIN}")]);
}

#[test]
fn models_exclude_tests_ghost_parameters_and_declared_effects() {
    for (head, body) in [
        ("fn f();", "#[test] fn f() {}"),
        ("fn f(ghost x: u8);", "fn f(ghost x: u8) {}"),
        ("fn f() uses io;", "fn f() {}"),
    ] {
        let spec = format!(r#"#[contract_model("{PIN}")] {head}"#);
        let errors = check(&spec, &format!("{body} fn main() {{}}")).unwrap_err();
        assert!(errors.iter().any(|e| e.code == makoto_syntax::codes::BAD_ATTRIBUTE), "{errors:?}");
    }
}

#[test]
fn the_model_and_positional_layout_participate_in_interface_comparison() {
    let attr = format!(r#"#[contract_model("{PIN}")]"#);
    let spec = format!("{attr} {HEAD}");
    let owners = BTreeMap::from([("main".into(), "probe".into())]);
    let compare = |old: &str, new: &str, body: &str| {
        let a = check(old, body).unwrap();
        let b = check(new, body).unwrap();
        let diff = surface::compare(&a.surface, &owners, &b.surface, &owners).unwrap();
        let pick = diff.entries.iter().find(|e| e.key.2 == "pick").unwrap();
        assert_eq!(pick.skipped, old == new, "{diff:?}");
        diff.breaks.into_iter().map(|b| b.rule).collect::<Vec<_>>()
    };
    assert!(compare(HEAD, &spec, BODY).is_empty());
    assert!(compare(&spec, &spec, BODY).is_empty());
    let cases = format!(r#"#[contract_cases("(1) => (1)")] {HEAD}"#);
    assert_eq!(compare(&cases, &spec, BODY), ["contract-cases"]);
    for other in [HEAD, &cases, &spec.replace("0123", "1234")] {
        assert_eq!(compare(&spec, other, BODY), ["contract-model"]);
    }
    let body = "pub fn pick(p: &Pair) -> u8 { p.x } fn main() {}";
    let spec = format!("pub struct Pair {{ pub x: u8, pub y: u8 }} {attr} pub fn pick(p: &Pair) -> u8;");
    let moved = spec.replace("x: u8, pub y", "y: u8, pub x");
    assert_eq!(compare(&spec, &moved, body), ["contract-model-layout"]);
}
