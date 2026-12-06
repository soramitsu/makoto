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
fn module_numbers_and_comparison_bytes_ignore_unrelated_owner_keys() {
    let source = "mod aliases; mod model; pub spec fn rate(x: int) -> int { x } fn main() {}";
    let package = |main: &str| check(&[
        ("src/main.mkt", main),
        ("src/aliases.mkt", "pub type Count = u8;"),
        ("src/model.mkt", "pub enum Coin { A, B }"),
    ]);
    let old = package(source);
    let new = package(&source.replace("{ x }", "{ x + 1 }"));
    let owners = owners(&old);
    let mut extra = owners.clone();
    extra.insert("aardvark".into(), "unrelated".into());
    let req = compat::Request {
        key: ("fixture".into(), "main".into(), "rate".into(), "spec_fn".into()), slot: None,
        old: compat::Subject::SpecFunction(SpecFnId(0)), new: compat::Subject::SpecFunction(SpecFnId(0)),
    };
    let build = |a, b| compat::build(&old.program, a, &new.program, b, std::slice::from_ref(&req)).unwrap();
    let ctx = build(&owners, &owners);
    assert!(ctx.unknown.is_empty() && !ctx.entries.is_empty());
    assert!(ctx.entries.iter().all(|e| e.id.starts_with("compat_old_1::rate#")));
    for other in [build(&extra, &owners), build(&owners, &extra)] {
        assert_eq!(ctx.program.to_canonical_json().unwrap(), other.program.to_canonical_json().unwrap());
        assert_eq!(ukehi::emit(&ctx.program, &ctx.obligations).unwrap(),
                   ukehi::emit(&other.program, &other.obligations).unwrap());
        assert_eq!(ctx.unknown, other.unknown);
        assert_eq!(ctx.entries.len(), other.entries.len());
        for (a, b) in ctx.entries.iter().zip(&other.entries) {
            assert_eq!((&a.id, &a.key, &a.slot, a.rule, &a.binders),
                       (&b.id, &b.key, &b.slot, b.rule, &b.binders));
        }
    }
    // Transparent aliases have no Core declaration, but their file still names a module.
    let mut missing = owners.clone();
    missing.remove("aliases");
    assert!(compat::build(&old.program, &missing, &new.program, &owners, &[]).unwrap_err().contains("missing old owner for module aliases"));
    assert!(compat::build(&old.program, &owners, &new.program, &missing, &[]).unwrap_err().contains("missing new owner for module aliases"));
}

#[test]
fn unsupported_comparisons_identify_the_slot_in_the_reason() {
    let source = "type Item = u8 where self < 5; pub struct Container { pub items: [Item; 2] } fn main() {}";
    let old = check(&[("src/main.mkt", source)]);
    let new = check(&[("src/main.mkt", &source.replace("= u8", "= u16"))]);
    let (_, ctx) = comparison(&old, &new);
    let reasons: Vec<_> = ctx.unknown.iter().filter(|(k, _)| k.2 == "Container").map(|(_, r)| r.as_str()).collect();
    let [reason, field_reason] = reasons.as_slice() else {
        panic!("expected both Container and its array field to be unsupported: {reasons:?}");
    };
    assert_eq!(*field_reason, format!("field/items: {reason}"));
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
fn private_result_type_correspondence_refutes_both_directions() {
    let client = "mod m;
        fn main() {
            let mut v = m::get();
            let mut i: u8 = 0;
            while i < 2 invariant i <= 2 decreases 2 - i { v = 3; i = i + 1; }
            assert v < 5;
        }";
    let src = "type R = u8 where self < 5; pub fn get() -> R ensures result == 1 { 1 }";
    let old = check(&[("src/main.mkt", client), ("src/m.mkt", src)]);
    let wide = check(&[("src/main.mkt", client), ("src/m.mkt", &src.replace("< 5", "< 10"))]);
    for (a, b) in [(&old, &wide), (&wide, &old)] {
        let (delta, ctx) = comparison(a, b);
        assert!(delta.breaks.is_empty() && delta.unknown.is_empty() && ctx.unknown.is_empty());
        let row = ctx.entries.iter().find(|e| e.key.2 == "R" && e.rule == Rule::TypeCorrespondence)
            .expect("private executable result must have a membership correspondence");
        assert!(row.rule.is_public_preservation());
        check_closed(&compat::refutation(&ctx, &row.id, &[json!("5")]).unwrap(), true);
        check_closed(&compat::refutation(&ctx, &row.id, &[json!("3")]).unwrap(), false);
    }
    assert!(comparison(&old, &old).1.entries.is_empty());
}
