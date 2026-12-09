use super::*;
use crate::compat::{build, refutation, Request, Subject};
use crate::DefinitionBodies;
use makoto_front::{check_package, source_map, Options};
use serde_json::json;

fn fixture(src: &str, spec: &str) -> Program {
    let files = [("src/main.mkt", src.as_bytes()), ("src/main.spec.mkt", spec.as_bytes())];
    check_package(&files, &Options { package: "fixture".into(), granted: None })
        .unwrap_or_else(|ds| panic!("{}", ds.render(&source_map(&files)))).program
}

fn nominal(p: &Program, name: &str) -> Ty {
    let i = p.types.iter().position(|d| d.name().name == name).unwrap();
    Ty::Refined(TypeId(i as u32))
}

#[test]
fn only_ensures_equivalence_reports_narrowing() {
    assert!(Rule::EnsuresEquivalence.is_narrowing());
    assert!(!Rule::EnsuresEquivalence.is_public_preservation());
    for rule in [Rule::Precondition, Rule::Outcome, Rule::SpecDomain, Rule::SpecEquality,
                 Rule::SpecResult, Rule::TypeCorrespondence, Rule::SealedExample,
                 Rule::Definedness, Rule::Refutation] {
        assert!(!rule.is_narrowing(), "{rule:?}");
    }
}

#[test]
fn refined_sequence_referents_keep_the_length_frame() {
    // The surface language restricts refinement bases to scalars. Give the goal builder
    // a refinement over each sequence shape directly to exercise its frame rule.
    for base in [Ty::Slice(Box::new(Ty::Bool)), Ty::Array(Box::new(Ty::Bool), 2)] {
        let mut p = fixture("type R = bool where true; pub fn touch(xs: &mut R) {} fn main() {}", "");
        let TypeDef::Refine(r) = &mut p.types[0] else { unreachable!() };
        r.base = base;
        let f = p.fns.iter().find(|f| f.name.name == "touch").unwrap();
        let names = BTreeMap::from([("main".into(), ("fixture".into(), "main".into()))]);
        let rows = generate(&p, Pair::Function(f, f), &names).unwrap();
        let row = rows.iter().find(|r| r.rule == Rule::Outcome && r.description == "OLD referent 1 keeps its length")
            .expect("missing length-preservation goal");
        let initial = row.goal.binders[0].bv.var();
        let final_value = row.goal.binders[2].bv.var();
        let frame = eq(seq_len(final_value), seq_len(initial));
        assert_eq!(row.goal.claim, frame);
        assert!(row.goal.hyps.iter().any(|h| h.term == frame && h.origin == "NEW referent 1 keeps its length"));
        assert!(row.binders[2].guards.contains(&frame));
    }
}

#[test]
fn refined_enum_uses_variant_names_in_both_worlds() {
    let src = "pub enum Flag { On, Off } pub type Bit = Flag where self == Flag::On; fn main() {}";
    let old = fixture(src, "");
    let new = fixture(&src.replace("On, Off", "Off, On").replace("== Flag::On", "== Flag::Off"), "");
    let a = nominal(&old, "Bit");
    let b = nominal(&new, "Bit");
    let req = Request {
        slot: None,
        key: ("fixture".into(), "main".into(), "Bit".into(), "refinement".into()),
        old: Subject::Type(a.clone()), new: Subject::Type(b.clone()),
    };
    let owners = BTreeMap::from([("main".into(), "fixture".into())]);
    let ctx = build(&old, &owners, &new, &owners, &[req]).unwrap();
    assert!(ctx.unknown.is_empty(), "{:?}", ctx.unknown);
    let defs = DefinitionBodies::from_program(&ctx.program).unwrap();
    let id = &ctx.entries.iter().find(|e| e.rule == Rule::TypeCorrespondence).unwrap().id;
    for variant in ["On", "Off"] {
        let closed = refutation(&ctx, id, &[json!(["fixture/main::Flag", variant])]).unwrap();
        let mut g = closed.obligations.list[0].goal.clone();
        defs.compute(&mut g);
        assert_eq!(g.claim, Term::True);
    }

    // Rebuild a nested option from a closed OLD value and inspect the actual NEW result.
    let names = BTreeMap::from([
        ("compat_old_0".into(), ("fixture".into(), "main".into())),
        ("compat_new_0".into(), ("fixture".into(), "main".into())),
    ]);
    let p = &ctx.program;
    let tr = Transport { p, names: &names };
    let flag = |module: &str| TypeId(p.types.iter().position(|t|
        t.name().module == module && t.name().name == "Flag").unwrap() as u32);
    let bit = |module: &str| Ty::Refined(TypeId(p.types.iter().position(|t|
        t.name().module == module && t.name().name == "Bit").unwrap() as u32));
    let opt = |m| Ty::Option(Box::new(bit(m)));
    let (x, y) = ("compat_old_0", "compat_new_0");
    for index in [0, 1] {
        let old = app1("some", crate::render::variant_term(p, flag(x), index, Span::DUMMY).unwrap());
        let new = tr.value(&opt(x), &opt(y), old).unwrap();
        for expected in [0, 1] {
            let answer = app1("some", crate::render::variant_term(p, flag(y), expected, Span::DUMMY).unwrap());
            let mut g = Goal { binders: vec![], hyps: vec![], claim: eq(new.clone(), answer) };
            defs.compute(&mut g);
            assert_eq!(g.claim, if expected == 1-index { Term::True } else { Term::False });
        }
    }
}

#[test]
fn negative_example_guards_later_partial_guarantees_by_the_prefix() {
    let src = "pub fn pick() -> u8 { 1 } fn main() {}";
    let old = fixture(src, "pub fn pick() -> u8 ensures result > 0; example pick() != 0;");
    let owners = BTreeMap::from([("main".into(), "fixture".into())]);
    for (guard, expect_failure) in [("result > 0", false), ("result >= 0", true)] {
        let new = fixture(src, &format!("pub fn pick() -> u8 ensures {guard} ensures 10 / result > 0;"));
        let req = Request {
            slot: None,
            key: ("fixture".into(), "main".into(), "@example1".into(), "example".into()),
            old: Subject::Example(0), new: Subject::Function(old.examples[0].callee),
        };
        let ctx = build(&old, &owners, &new, &owners, &[req]).unwrap();
        assert!(ctx.unknown.is_empty(), "{:?}", ctx.unknown);
        let defs = DefinitionBodies::from_program(&ctx.program).unwrap();
        let wd = ctx.entries.iter().find(|e| e.rule == Rule::Definedness).unwrap();
        let (_, row) = ctx.obligations.get(&wd.id).unwrap();
        let mut parts: Vec<Term> = row.goal.hyps.iter().map(|h| h.term.clone()).collect();
        parts.push(not(row.goal.claim.clone()));
        let mut violation = Goal { binders: vec![], hyps: vec![], claim: conj(parts) };
        defs.compute(&mut violation);
        assert_eq!(violation.claim, if expect_failure { Term::True } else { Term::False });
        assert!(refutation(&ctx, &wd.id, &[]).is_err());
        let last = ctx.entries.last().unwrap();
        let closed = refutation(&ctx, &last.id, &[]).unwrap();
        let mut failure = closed.obligations.list[0].goal.clone();
        defs.compute(&mut failure);
        // In one case the negative observation still holds. In the other the required
        // definedness premise fails. Neither gives a checked public counterexample.
        assert_eq!(failure.claim, Term::False);
    }
}

#[test]
fn narrowing_ranges_over_old_entries_and_old_typed_outcomes() {
    let source = "pub fn pick(x: u8) -> u8 { x } fn main() {}";
    let old = fixture(source, "pub fn pick(x: u8) -> u8 ensures result <= u8::MAX;");
    let owners = BTreeMap::from([("main".into(), "fixture".into())]);
    let pick = |p: &Program| FnId(p.fns.iter().position(|f| f.name.name == "pick").unwrap() as u32);
    for (new_ensures, equal_at_zero) in [("x > 0 || result > 0", false), ("true", true)] {
        let new = fixture(source, &format!("pub fn pick(x: u8) -> u8 requires x > 0 ensures {new_ensures};"));
        let req = Request {
            slot: None,
            key: ("fixture".into(), "main".into(), "pick".into(), "fn".into()),
            old: Subject::Function(pick(&old)), new: Subject::Function(pick(&new)),
        };
        let ctx = build(&old, &owners, &new, &owners, &[req]).unwrap();
        let row = ctx.entries.iter().find(|e| e.rule == Rule::EnsuresEquivalence).unwrap();
        assert_eq!(row.binders[1].side, Side::Old);
        let original = &ctx.obligations.get(&row.id).unwrap().1.goal;
        assert!(original.hyps.iter().all(|h| !h.origin.starts_with("NEW")));
        let defs = DefinitionBodies::from_program(&ctx.program).unwrap();
        for (entry, result, green) in [(0, 0, equal_at_zero), (1, 0, true), (0, 256, true)] {
            let mut term = imp_chain(original.hyps.iter().map(|h| h.term.clone()).collect(), original.claim.clone());
            for (b, n) in original.binders.iter().zip([entry, result]).rev() {
                term = Term::Let(b.bv.clone(), b.carrier.clone(), Box::new(int(n)), Box::new(term));
            }
            let mut closed = Goal { binders: vec![], hyps: vec![], claim: term };
            defs.compute(&mut closed);
            assert_eq!(closed.claim, if green { Term::True } else { Term::False });
        }
    }
}

#[test]
fn comparison_keeps_the_old_examples_and_nested_calls_in_their_own_definition_world() {
    let source = r#"
#[derive(Copy)]
pub struct Cell { pub data: [u8; 2] }
pub const START: u8 = 1;
spec fn make(n: u8) -> Cell { Cell { data: [n,n] } }
pub spec fn valid(n: u8) -> bool {
    let candidate: Option<Cell> = Some(make(n));
    match candidate {
        Some(c) => forall |i in 0..2| c.data[i] == START,
        None => false,
    }
}
"#;
    let spec = "pub fn set(x: &mut u8) ensures x == START;\nexample set(0 => START);\n";
    let proof =
        "pub lemma check(n: u8) requires valid(n) ensures n == START { assert n == START; }";
    let load = |s: &str| {
        let spec = format!("{s}\n{spec}");
        let files = [
            (
                "src/main.mkt",
                "pub fn set(x: &mut u8) { x = 1; } fn main() {}".as_bytes(),
            ),
            ("src/main.spec.mkt", spec.as_bytes()),
            ("src/main.proof.mkt", proof.as_bytes()),
        ];
        check_package(
            &files,
            &Options {
                package: "fixture".into(),
                granted: None,
            },
        )
        .unwrap_or_else(|ds| panic!("{}", ds.render(&source_map(&files))))
        .program
    };
    let old = load(source);
    let new = load(&source.replace("START: u8 = 1", "START: u8 = 2"));
    let owners = BTreeMap::from([("main".into(), "fixture".into())]);
    let request = |name: &str, kind: &str, old, new| Request {
        slot: None,
        key: ("fixture".into(), "main".into(), name.into(), kind.into()),
        old,
        new,
    };
    let valid = |p: &Program| {
        Subject::SpecFunction(SpecFnId(
            p.spec_fns
                .iter()
                .position(|s| s.name.name == "valid")
                .unwrap() as u32,
        ))
    };
    let checks = [
        request("valid", "spec", valid(&old), valid(&new)),
        request(
            "check",
            "lemma",
            Subject::Lemma(LemmaId(0)),
            Subject::Lemma(LemmaId(0)),
        ),
        request(
            &old.examples[0].name.name,
            "example",
            Subject::Example(0),
            Subject::Function(new.examples[0].callee),
        ),
    ];
    let ctx = build(&old, &owners, &new, &owners, &checks).unwrap();
    assert!(ctx.unknown.is_empty(), "{:?}", ctx.unknown);
    assert_eq!(ctx.qualified_type(TypeId(0)), Some("fixture/main::Cell"));
    assert_eq!(ctx.qualified_type(TypeId(1)), Some("fixture/main::Cell"));
    let defs = DefinitionBodies::from_program(&ctx.program).unwrap();
    for (side, expected) in [("old", 1), ("new", 2)] {
        for n in [1, 2] {
            let head = Term::SpecFn {
                module: format!("compat_{side}_0"),
                name: "valid".into(),
            };
            let mut goal = crate::Goal {
                binders: vec![],
                hyps: vec![],
                claim: crate::term::app(head, vec![crate::term::int(n)]),
            };
            defs.compute(&mut goal);
            assert_eq!(
                goal.claim,
                if n == expected {
                    Term::True
                } else {
                    Term::False
                }
            );
        }
    }
    for rule in [Rule::SpecEquality, Rule::Outcome] {
        assert!(ctx.entries.iter().any(|e| e.rule == rule));
    }
    let (entry, observation) = ctx
        .entries
        .iter()
        .zip(&ctx.obligations.list)
        .find(|(_, o)| o.description == "NEW admits OLD observation")
        .unwrap();
    assert_eq!(entry.rule, Rule::SealedExample);
    assert_eq!(
        observation.goal.claim,
        crate::term::eq(crate::term::int(1), crate::term::int(2))
    );
}
