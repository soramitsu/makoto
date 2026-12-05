mod compat_support;

use compat_support::*;
use makoto_base::{digest, to_canonical, DigestKind};
use makoto_core::{SpecFnId, SpecKind};
use serde_json::json;
use ukehi::compat::{self, Provenance, Role, Rule};

fn check_closed(ctx: &compat::Context, expected: bool) {
    let mut goal = ctx.obligations.list[0].goal.clone();
    assert!(goal.binders.is_empty() && goal.hyps.is_empty());
    ukehi::DefinitionBodies::from_program(&ctx.program).unwrap().compute(&mut goal);
    assert_eq!(goal.claim, if expected { ukehi::term::Term::True } else { ukehi::term::Term::False });
}

#[test]
fn transfer_comment_changes_the_interface_and_skips_every_semantic_entry() {
    let (old, old_text) = example("transfer", |_| {});
    let (new, new_text) = example("transfer", |s| s.insert_str(0, "// release note\n"));
    // The bank module has no imported specification. Use the exact singleton interface
    // record from ofuda::interface_digests without adding a driver dependency to Ukehi.
    let bank = |spec: &str| {
        let v = json!({"edition":"2027", "spec":digest(DigestKind::Source, spec.as_bytes()).to_string(), "uses":[]});
        digest(DigestKind::Interface, to_canonical(&v).unwrap().as_bytes())
    };
    assert_ne!(bank(&old_text), bank(&new_text));
    let (delta, ctx) = comparison(&old, &new);
    assert!(delta.breaks.is_empty() && delta.unknown.is_empty());
    assert!(delta.entries.iter().any(|e| e.key.2 == "transfer"));
    assert_eq!(delta.entries.iter().filter(|e| e.key.3 == "example").count(), 4);
    assert!(delta.entries.iter().all(|e| e.skipped && Some(e.old_digest) == e.new_digest));
    assert!(ctx.unknown.is_empty() && ctx.obligations.is_empty());
}

#[test]
fn failed_transfer_uses_independent_final_values_and_closed_refutation() {
    let (old, _) = example("transfer", |_| {});
    let (new, _) = example("transfer", weaken_transfer);
    let (delta, ctx) = comparison(&old, &new);
    assert!(delta.breaks.is_empty() && delta.unknown.is_empty() && ctx.unknown.is_empty());
    assert!(ctx.entries.iter().any(|e| e.rule == Rule::EnsuresEquivalence));
    let n = ctx.entries.iter().position(|e| e.rule == Rule::Outcome &&
        ctx.obligations.get(&e.id).unwrap().1.description.contains("OLD ensures 2")).unwrap();
    let e = &ctx.entries[n];
    assert_eq!(e.binders.iter().map(|b| &b.role).collect::<Vec<_>>(),
        [&Role::Entry(0), &Role::Entry(1), &Role::Entry(2), &Role::Result, &Role::Final(0), &Role::Final(1)]);
    let closed = compat::refutation(&ctx, &e.id, &[json!("2"),json!("5"),json!("3"),json!(false),json!("1"),json!("6")]).unwrap();
    assert_eq!(ctx.program.to_canonical_json().unwrap(), closed.program.to_canonical_json().unwrap());
    assert_eq!(closed.obligations.len(), 1);
    check_closed(&closed, true);
    let unchanged_balances = [json!("2"), json!("5"), json!("3"), json!(false), json!("2"), json!("5")];
    check_closed(&compat::refutation(&ctx, &e.id, &unchanged_balances).unwrap(), false);
    assert_ne!(ukehi::emit(&ctx.program, &ctx.obligations).unwrap().goal_names[n].digest,
               ukehi::emit(&closed.program, &closed.obligations).unwrap().goal_names[0].digest);
}

#[test]
fn changed_sorted_and_closed_sequence_emit_deterministically() {
    let run = || {
        let (old, _) = example("search", |_| {});
        let (new, _) = example("search", weaken_sorted);
        let (delta, ctx) = comparison(&old, &new);
        assert!(delta.breaks.is_empty() && delta.unknown.is_empty() && ctx.unknown.is_empty());
        let e = ctx.entries.iter().find(|e| e.rule == Rule::SpecEquality && e.key.2 == "sorted").unwrap();
        let c = compat::refutation(&ctx, &e.id, &[json!(["1","0"])]).unwrap();
        assert_eq!(c.obligations.len(), 1);
        check_closed(&c, true);
        check_closed(&compat::refutation(&ctx, &e.id, &[json!(["0","1"])]).unwrap(), false);
        let universal = ukehi::emit(&ctx.program, &ctx.obligations).unwrap();
        let closed = ukehi::emit(&c.program, &c.obligations).unwrap();
        assert!(ctx.entries.iter().all(|r| ukehi::parse_id(&r.id).is_some()));
        let statement = &universal.goal(&e.id).unwrap().statement;
        assert!(statement.contains("MakotoPkg.m_compat_old_1.sf_sorted"));
        assert!(statement.contains("MakotoPkg.m_compat_new_1.sf_sorted"));
        (delta, universal, closed)
    };
    assert_eq!(run(), run());
}

#[test]
fn recursive_calls_remain_in_their_own_definition_table() {
    let src = "pub spec fn down(x: int) -> int decreases x { if x <= 0 { 0 } else { down(x - 1) } }\nfn main() {}";
    let old = check(&[("src/main.mkt", src)]);
    let new = check(&[("src/main.mkt", &src.replace("{ 0 }", "{ 1 }"))]);
    let (_, ctx) = comparison(&old, &new);
    assert_eq!(ctx.program.spec_fns.len(), 2);
    for (i, f) in ctx.program.spec_fns.iter().enumerate() {
        let mut calls = vec![];
        makoto_validate::build::visit_spec(&f.body, &mut |n| if let SpecKind::Call(id, _) = &n.kind { calls.push(*id) });
        assert_eq!(calls, [SpecFnId(i as u32)]);
        assert_eq!(f.name.module, ["compat_old_0", "compat_new_0"][i]);
    }
}

#[test]
fn qualification_distinguishes_lemma_conclusions_and_function_exits() {
    let f = check(&[
        ("src/main.mkt", "mod api; fn main() {}"),
        ("src/api.spec.mkt", "pub fn answer(i: u8) -> u8 requires i != 0 ensures result / i >= 0;\nexample answer(1) == 2;"),
        ("src/api.mkt", "pub fn answer(i: u8) -> u8 { assert true; i }"),
        ("src/api.proof.mkt", "lemma yes() ensures true {}"),
    ]);
    let obligations = ukehi::enumerate(&f.program).unwrap();
    let prov = |o| compat::provenance(&f.program, o);
    assert!(obligations.list.iter().any(|o| prov(o) == Provenance::Declaration));
    assert!(obligations.list.iter().any(|o| prov(o) == Provenance::Body));
    for name in ["api::answer", "api::yes"] {
        assert!(obligations.list.iter().any(|o| o.item == name && prov(o) == Provenance::BodyExit));
    }
    assert!(obligations.list.iter().any(|o| prov(o) == Provenance::Example));
}

#[test]
fn changed_measure_is_in_the_closure_and_each_recursive_definition() {
    let src = "pub spec fn down(x: int) -> int decreases x { if x <= 0 { 0 } else { down(x - 1) } }\nfn main() {}";
    let a = check(&[("src/main.mkt", src)]);
    let b = check(&[("src/main.mkt", &src.replace("decreases x", "decreases x + 1"))]);
    let (delta, ctx) = comparison(&a, &b);
    assert!(delta.breaks.is_empty() && delta.unknown.is_empty());
    let entry = delta.entries.iter().find(|e| e.key.2 == "down").unwrap();
    assert!(!entry.skipped && Some(entry.old_digest) != entry.new_digest);
    assert_ne!(ctx.program.spec_fns[0].decreases, ctx.program.spec_fns[1].decreases);
    assert!(ctx.entries.iter().any(|e| e.key.2 == "down" && e.rule == Rule::SpecEquality));
    assert!(comparison(&b, &b).0.entries.iter().all(|e| e.skipped));
}

#[test]
fn foreign_nominal_binding_tags_are_stable_across_module_renumbering() {
    use std::collections::BTreeMap;
    use makoto_core::TypeId;

    let env = |main, extra: bool| {
        let mut files = vec![("src/main.mkt", main), ("src/model.mkt", "pub enum Coin { A, B }")];
        if extra { files.push(("src/aardvark.mkt", "pub enum Coin { C }")); }
        check(&files)
    };
    let old = env("mod model; fn main() {}", false);
    let new = env("mod aardvark; mod model; fn main() {}", true);
    let a = BTreeMap::from([("main".into(), "app".into()), ("model".into(), "library".into())]);
    let mut b = a.clone();
    b.insert("aardvark".into(), "extra".into());
    let ctx = compat::build(&old.program, &a, &new.program, &b, &[]).unwrap();
    let tags: BTreeMap<_,_> = ctx.program.types.iter().enumerate().map(|(i,t)| {
        (t.name().module.as_str(), ctx.qualified_type(TypeId(i as u32)).unwrap())
    }).collect();
    assert_eq!(tags["compat_old_1"], "library/model::Coin");
    assert_eq!(tags["compat_new_2"], tags["compat_old_1"]);
    assert_eq!(tags["compat_new_0"], "extra/aardvark::Coin");
    assert_eq!(ctx.qualified_type(TypeId(42)), None);
}

#[test]
fn inferred_private_result_assignments_have_a_nonrefutable_transport_goal() {
    let src = "type R = u8 where self < 5; pub fn get() -> R { 0 } fn main() {}";
    let old = check(&[("src/main.mkt", src)]);
    let new = check(&[("src/main.mkt", &src.replace("< 5", "< 4"))]);
    let (delta, ctx) = comparison(&old, &new);
    assert!(delta.breaks.is_empty() && delta.unknown.is_empty() && ctx.unknown.is_empty());
    let row = ctx.entries.iter().find(|e| e.rule == Rule::ResultAssignment).unwrap();
    assert_eq!(row.key.2, "get");
    assert_eq!(row.slot.as_deref(), Some("inferred-result"));
    assert!(!row.rule.is_public_preservation());
    assert!(compat::refutation(&ctx, &row.id, &[json!("4")]).is_err());
    let (_, same) = comparison(&old, &old);
    assert!(same.entries.is_empty());
}
