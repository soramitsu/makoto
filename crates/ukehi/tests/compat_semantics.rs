//! Witnesses exercise both directions of each implication and the binding of both worlds.
mod compat_support;
use compat_support::{check, comparison};
use makoto_front::FrontOutput;
use serde_json::{json, Value};
use ukehi::compat::{refutation, Context, Role, Rule};
use ukehi::term::Term;
use ukehi::DefinitionBodies;

fn main_file(text: &str) -> FrontOutput {
    check(&[("src/main.mkt", text)])
}

/// Evaluate the actual regenerated closed statements, including every antecedent.
/// The command-level integration tests additionally require native evidence and replay.
fn refutes(ctx: &Context, name: &str, rule: Rule, bindings: Value) -> bool {
    let defs = DefinitionBodies::from_program(&ctx.program).unwrap();
    let entries: Vec<_> = ctx.entries.iter().filter(|e| e.key.2 == name && e.rule == rule).collect();
    assert!(!entries.is_empty(), "missing {name} {rule:?}, unsupported: {:?}", ctx.unknown);
    let mut failed = false;
    for e in entries {
        let closed = refutation(ctx, &e.id, bindings.as_array().unwrap()).unwrap();
        let mut goal = closed.obligations.list[0].goal.clone();
        assert!(goal.binders.is_empty() && goal.hyps.is_empty());
        defs.compute(&mut goal);
        match goal.claim {
            Term::True => failed = true,
            Term::False => {}
            other => panic!("closed {} did not reduce: {other:?}", e.id),
        }
    }
    failed
}

#[test]
fn rate_unfolds_through_changed_private_helper() {
    let src = "spec fn helper(x: int) -> int { x }
               pub spec fn rate(x: int) -> int { helper(x) } fn main() {}";
    let old = main_file(src);
    let changed = main_file(&src.replace("{ x }", "{ x + 1 }"));
    let (facts, ctx) = comparison(&old, &changed);
    assert!(facts.breaks.is_empty());
    assert!(!facts.entries.iter().find(|e| e.key.2 == "rate").unwrap().skipped);
    assert!(refutes(&ctx, "rate", Rule::SpecEquality, json!(["0"])));
    let equivalent = main_file(&src.replace("{ x }", "{ x + 0 }"));
    let (_, ctx) = comparison(&old, &equivalent);
    assert!(!refutes(&ctx, "rate", Rule::SpecEquality, json!(["0"])));
    let (unchanged, ctx) = comparison(&old, &old);
    assert!(unchanged.entries.iter().all(|e| e.skipped) && ctx.entries.is_empty());
}

#[test]
fn strengthened_spec_domain_is_checked_on_old_domain() {
    let src = "pub spec fn rate(x: int) -> int requires x >= 0 { x } fn main() {}";
    let (_, ctx) = comparison(&main_file(src), &main_file(&src.replace(">= 0", "> 0")));
    assert!(refutes(&ctx, "rate", Rule::SpecDomain, json!(["0"])));
    assert!(!refutes(&ctx, "rate", Rule::SpecDomain, json!(["1"])));
    assert!(!refutes(&ctx, "rate", Rule::SpecDomain, json!(["-1"])));
}

#[test]
fn closed_old_examples_use_old_arguments_ghosts_final_values_and_results() {
    let old_decl = "spec fn seed() -> u8 { 0 }
        pub fn pick(v: &mut u8, ghost add: u8) -> u8
            ensures v == old(v) + add
            ensures result == 0 || result == 1;
        fn private() -> u8 ensures result == 0;
        example pick(0 => 1, 1) == seed();
        example pick(seed() => seed(), seed()) != 2;
        example private() == 0;";
    let old_body = "pub fn pick(v: &mut u8, ghost add: u8) -> u8 { 1 }
        fn private() -> u8 { 0 }";
    let new_decl = "spec fn seed() -> u8 { 1 }
        pub fn pick(v: &mut u8, ghost add: u8) -> u8
            ensures v == old(v) + add
            ensures result == 1 || result == 2;";
    let package = |decl, body| check(&[
        ("src/main.mkt", "mod items; fn main() {}"), ("src/items.mkt", body),
        ("src/items.spec.mkt", decl),
    ]);
    let old = package(old_decl, old_body);
    let new = package(new_decl, "pub fn pick(v: &mut u8, ghost add: u8) -> u8 { 1 }");
    let (delta, ctx) = comparison(&old, &new);
    assert!(delta.breaks.is_empty(), "{:?}", delta.breaks);
    assert!(ctx.entries.iter().all(|e| e.key.2 != "@example3"));
    for name in ["@example1", "@example2"] {
        assert!(refutes(&ctx, name, Rule::SealedExample, json!([])));
    }
    let old_contract = new_decl.replace("1 || result == 2", "0 || result == 1");
    let (_, ctx) = comparison(&old, &package(&old_contract, "pub fn pick(v: &mut u8, ghost add: u8) -> u8 { 1 }"));
    for name in ["@example1", "@example2"] {
        assert!(!refutes(&ctx, name, Rule::SealedExample, json!([])));
    }
}

#[test]
fn negative_sealed_example_requires_its_outcome_to_fit_the_new_result_type() {
    let package = |spec: &str| check(&[("src/main.mkt", "mod m; fn main() {}"),
        ("src/m.spec.mkt", spec), ("src/m.mkt", "pub fn get() -> R { 1 }")]);
    let spec = "type R = u8 where self < 10; pub fn get() -> R ensures result == 1;";
    let old = package(&format!("{spec} example get() != 7;"));
    for (bound, invalidated) in [(5, true), (8, false)] {
        let new = package(&spec.replace("< 10", &format!("< {bound}")));
        let (_, ctx) = comparison(&old, &new);
        let row = ctx.entries.iter().find(|e| e.key.2 == "@example1" && e.rule == Rule::SealedExample
            && ctx.obligations.get(&e.id).unwrap().1.description == "NEW result is well-formed").unwrap();
        let closed = refutation(&ctx, &row.id, &[]).unwrap();
        let mut goal = closed.obligations.list[0].goal.clone();
        DefinitionBodies::from_program(&closed.program).unwrap().compute(&mut goal);
        assert_eq!(goal.claim, if invalidated { Term::True } else { Term::False });
    }
}

#[test]
fn changed_refinement_behind_the_same_name_compares_membership_both_ways() {
    let src = "const END: u8 = 7;
        pub type Digit = u8 where self < END;
        pub struct Number { pub digit: Digit }
        fn main() {}";
    let old = main_file(src);
    for (bound, differing) in [(8, "7"), (6, "6")] {
        let new = main_file(&src.replace("= 7;", &format!("= {bound};")));
        let (facts, ctx) = comparison(&old, &new);
        assert!(facts.breaks.is_empty(), "{:?}", facts.breaks);
        assert!(refutes(&ctx, "Digit", Rule::TypeCorrespondence, json!([differing])));
        assert!(!refutes(&ctx, "Digit", Rule::TypeCorrespondence, json!(["0"])));
        // The field reaches the same refinement in its own environment. Its binder
        // ranges over the whole struct carrier, including values outside OLD's subset.
        let tag = format!("{}/main::Number", old.program.package);
        assert!(refutes(&ctx, "Number", Rule::TypeCorrespondence, json!([[tag, {"digit":differing}]])));
    }
}

#[test]
fn ghost_entries_and_compound_old_bind_the_whole_before_state() {
    let signature = "pub fn sum(x: &mut u8, y: &mut u8, z: &u8, ghost k: int)";
    let old = main_file(&format!("{signature}
        requires k >= 0
        ensures x == old(x + y) + k && y == old(y) && z == old(z)
        {{}} fn main() {{}}"));
    let new = main_file(&format!("{signature} requires k > 0 {{}} fn main() {{}}"));
    let (_, ctx) = comparison(&old, &new);
    assert!(refutes(&ctx, "sum", Rule::Precondition, json!(["2","3","8","0"])));
    assert!(!refutes(&ctx, "sum", Rule::Precondition, json!(["2","3","8","1"])));
    let rows: Vec<_> = ctx.entries.iter().filter(|e| e.key.2 == "sum" && e.rule == Rule::Outcome).collect();
    assert!(!rows.is_empty());
    assert_eq!(rows[0].binders.iter().map(|b| b.role).collect::<Vec<_>>(), [
        Role::Entry(0), Role::Entry(1), Role::Entry(2), Role::Entry(3), Role::Result,
        Role::Final(0), Role::Final(1),
    ]);
    assert!(!refutes(&ctx, "sum", Rule::Outcome, json!(["2","3","8","1",null,"6","3"])));
    assert!(refutes(&ctx, "sum", Rule::Outcome, json!(["2","3","8","1",null,"5","3"])));
    assert!(refutation(&ctx, &rows[0].id, json!(["2","3","8","1",null,"6","3","7"]).as_array().unwrap()).is_err());
}

#[test]
fn lemma_has_one_unit_outcome_and_no_mutable_referents() {
    let old = main_file("pub lemma nonnegative(x: int) requires x >= 0 ensures x > 0 {} fn main() {}");
    let new = main_file("pub lemma nonnegative(x: int) requires x >= 0 ensures true {} fn main() {}");
    let (_, ctx) = comparison(&old, &new);
    assert!(refutes(&ctx, "nonnegative", Rule::Outcome, json!(["0",null])));
    assert!(!refutes(&ctx, "nonnegative", Rule::Outcome, json!(["1",null])));
    assert!(!refutes(&ctx, "nonnegative", Rule::Outcome, json!(["-1",null])));
    assert!(ctx.entries.iter().filter(|e| e.rule == Rule::Outcome)
        .all(|e| e.binders.len() == 2 && e.binders[1].role == Role::Result));
}

#[test]
fn private_refinements_on_value_inputs_and_results_use_the_correct_domain() {
    let src = "type Small = u8 where self < 4;
        type Input = u8 where self < 4;
        pub fn pass(x: Input) -> Small { x } fn main() {}";
    let old = main_file(src);
    let wide = main_file(&src.replace("< 4", "< 5"));
    let (facts, ctx) = comparison(&old, &wide);
    assert!(facts.entries.iter().all(|e| e.key.2 != "Input"));
    assert!(refutes(&ctx, "Small", Rule::TypeCorrespondence, json!(["4"])));
    assert!(refutes(&ctx, "pass", Rule::Outcome, json!(["1","4"])));
    assert!(!refutes(&ctx, "pass", Rule::Outcome, json!(["1","3"])));
    let outcome = ctx.entries.iter().find(|e| e.key.2 == "pass" && e.rule == Rule::Outcome).unwrap();
    // 4 is admissible as a NEW result, but not as an OLD entry. 5 is outside both.
    for invalid in [json!(["4","4"]), json!(["1","5"])] {
        assert!(refutation(&ctx, &outcome.id, invalid.as_array().unwrap()).is_err());
    }
    let (_, ctx) = comparison(&wide, &old);
    assert!(refutes(&ctx, "Small", Rule::TypeCorrespondence, json!(["4"])));
    assert!(refutes(&ctx, "pass", Rule::Precondition, json!(["4"])));
    assert!(!refutes(&ctx, "pass", Rule::Precondition, json!(["3"])));
}

#[test]
fn private_struct_result_correspondence_includes_hidden_fields() {
    let client = "mod m;
        fn main() {
            let mut s = m::get();
            let mut i: u8 = 0;
            while i < 2 invariant i <= 2 decreases 2 - i { s = m::get(); i = i + 1; }
            assert m::peek(s) < 5 by unfold(m::peek);
        }";
    let spec = "type R = u8 where self < 5;
        #[derive(Copy)] struct S { secret: R }
        pub spec fn peek(s: S) -> u8 { s.secret }
        pub fn get() -> S ensures peek(result) == 1;
        example get() == S { secret: 1 };
        example get() != S { secret: 2 };";
    let package = |spec: &str| check(&[("src/main.mkt", client), ("src/m.spec.mkt", spec),
        ("src/m.mkt", "pub fn get() -> S { S { secret: 1 } }")]);
    let a = package(spec);
    let b = package(&spec.replace("< 5", "< 10"));
    let tag = format!("{}/m::S", a.program.package);
    for (old, new) in [(&a, &b), (&b, &a)] {
        let (facts, ctx) = comparison(old, new);
        assert!(facts.breaks.is_empty() && facts.unknown.is_empty() && ctx.unknown.is_empty());
        assert!(refutes(&ctx, "S", Rule::TypeCorrespondence, json!([[tag, {"secret":"5"}]])));
        assert!(!refutes(&ctx, "S", Rule::TypeCorrespondence, json!([[tag, {"secret":"3"}]])));
    }
}

#[test]
fn hidden_representation_change_leaves_unsupported_comparison_open() {
    let src = "pub struct Handle { hidden: u8 }
        pub spec fn observe(h: Handle) -> bool { true } fn main() {}";
    let (facts, ctx) = comparison(&main_file(src), &main_file(&src.replace("hidden: u8", "tag: bool")));
    assert!(facts.breaks.is_empty());
    assert!(facts.unknown.iter().any(|u| u.finding.key.2 == "Handle"));
    assert!(ctx.unknown.iter().any(|(k, _)| k.2 == "observe"));
    assert!(ctx.entries.iter().all(|e| e.key.2 != "observe"));
}

#[test]
fn nominal_results_use_old_wire_names_and_transport_by_field_and_variant_name() {
    let src = "pub enum Tag { A, B }
        pub struct Item { pub tag: Tag, pub code: u8 }
        pub fn read(i: &Item) -> Item ensures result.tag == i.tag {
            Item { tag: i.tag, code: i.code }
        }
        fn main() {}";
    let new = src.replace("A, B", "B, A")
        .replace("pub tag: Tag, pub code: u8", "pub code: u8, pub tag: Tag")
        .replace("ensures result.tag == i.tag", "ensures true");
    let old = main_file(src);
    let (facts, ctx) = comparison(&old, &main_file(&new));
    assert!(facts.breaks.is_empty() && facts.unknown.is_empty());
    let value = |tag: &str| json!([
        format!("{}/main::Item", old.program.package),
        {"code":"3", "tag":[format!("{}/main::Tag", old.program.package),tag]},
    ]);
    assert!(refutes(&ctx, "read", Rule::Outcome, json!([value("A"), value("B")])));
    assert!(!refutes(&ctx, "read", Rule::Outcome, json!([value("A"), value("A")])));
}
