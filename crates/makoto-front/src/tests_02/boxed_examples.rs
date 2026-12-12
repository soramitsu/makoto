use super::*;

const ROOT: &str = "mod history; fn main() {}";
const IMPL: &str = r#"
pub fn keep(n: Box<Node>) -> Box<Node> { n }
pub fn first(s: &Store) -> u8 {
    match s.undo { Some(n) => (*n).key, None => 0 }
}
pub fn set(b: &mut Box<u8>) { *b = 8; }
"#;
const SPEC: &str = r#"
pub struct Node { pub key: u8 }
pub struct Store { pub undo: Option<Box<Node>> }
pub fn keep(n: Box<Node>) -> Box<Node> ensures result.key == n.key;
pub fn first(s: &Store) -> u8
    ensures match s.undo { Some(n) => result == n.key, None => result == 0 };
pub fn set(b: &mut Box<u8>);

example keep(Node { key: 7 }) == Node { key: 7 };
example keep(Node { key: 7 }) != Node { key: 8 };
example first(Store { undo: Some(Node { key: 9 }) }) == 9;
example set(1 => 8);
"#;

fn check(spec: &str) -> Result<Program, Diagnostics> {
    lower_02(&[
        ("src/main.mkt", ROOT),
        ("src/history.mkt", IMPL),
        ("src/history.spec.mkt", spec),
    ])
}

#[test]
fn closed_boxes_supply_fresh_owners_for_arguments_and_outcomes() {
    let p = check(SPEC).unwrap();
    makoto_validate::validate(&p).unwrap();
    assert!(makoto_validate::validate::require_profile_01(&p).is_err());
    let arg = &p.examples[0].args[0].before;
    let SpecKind::Coerce(inner) = &arg.kind else { panic!() };
    assert_eq!(arg.ty, Ty::Box(Box::new(inner.ty.clone())));
    let run = makoto_interp::Interpreter::new(&p).unwrap().run_examples(&mut Vec::new()).unwrap();
    assert_eq!(run.examples.len(), 4);
    for (example, result) in p.examples.iter().zip(&run.examples) {
        assert!(result.passed(), "{result:?}");
        assert_eq!(result.run.as_ref().unwrap().allocations, 0);
        if example.positive {
            assert_eq!(result.stated_outcome_matches, Some(true));
        }
    }
    let bad = check(&SPEC.replace("== Node { key: 7 }", "== Node { key: 8 }")).unwrap();
    let run = makoto_interp::Interpreter::new(&bad).unwrap().run_examples(&mut Vec::new()).unwrap();
    assert!(!run.examples[0].passed());
    assert_eq!(run.examples[0].stated_outcome_matches, Some(false));
}

#[test]
fn closed_boxes_require_the_exact_payload_and_example_context() {
    for wrong in ["7u8", "Store { undo: None }", "true"] {
        let ds = check(&SPEC.replacen("keep(Node { key: 7 })", &format!("keep({wrong})"), 1)).unwrap_err();
        assert!(ds.iter().any(|d| d.code == codes::TYPE_MISMATCH), "{ds:?}");
    }
    err02("spec fn bad() -> Box<u8> { 8u8 } fn main() {}", codes::TYPE_MISMATCH);
    err02("fn bad() -> Box<u8> { 8u8 } fn main() {}", codes::TYPE_MISMATCH);
    let p = check(SPEC).unwrap();
    let mut wrong = p.clone();
    let SpecKind::Coerce(inner) = &mut wrong.examples[0].args[0].before.kind else { panic!() };
    inner.kind = SpecKind::Bool(true);
    inner.ty = Ty::Bool;
    let errors = makoto_validate::validate(&wrong).unwrap_err();
    assert!(errors.iter().any(|d| d.code == "E0903"), "{errors:?}");
    let mut escaped = p.clone();
    let expr = escaped.examples[0].args[0].before.clone();
    let f = makoto_validate::build::SpecFnBuilder::new("history", "bad_box", expr.ty.clone());
    escaped.spec_fns.push(f.finish(None, expr));
    let errors = makoto_validate::validate(&escaped).unwrap_err();
    assert!(errors.iter().any(|d| d.code == "E0903"), "{errors:?}");
}
