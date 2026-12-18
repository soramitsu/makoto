//! A native closed-test statement binds one site in the checked Core, while
//! the ordinary enumeration and Lean statements stay available unchanged.

use makoto_base::{digest, to_canonical, DigestKind};
use makoto_core::*;
use makoto_validate::build::*;
use serde_json::json;
use ukehi::{closed_test_digest, closed_test_sites, closed_test_statement, Class, Rules, CLOSED_TEST_RULE_VERSION};

fn test_fn(name: &str) -> FnBuilder {
    let mut f = FnBuilder::new("main", name, Ty::Unit);
    f.test();
    f
}

#[test]
fn eligibility_tracks_the_whole_executable_body_and_only_the_test() {
    let mut b = ProgramBuilder::new("sites");
    let helper = b.add_fn(
        FnBuilder::new("main", "helper", Ty::Unit)
            .finish(vec![ghost(GhostKind::AssertBy { prop: s_bool(true), steps: vec![] }), ret_unit()]),
    );
    let test = b.add_fn(test_fn("branches").finish(vec![
        call(None, helper, vec![]),
        if_(cbool(true), vec![assert_(s_bool(true))], vec![assert_(s_bool(false))]),
        switch(
            cbool(false),
            vec![(Pattern::Bool(true), vec![assert_(s_bool(false))]), (Pattern::Bool(false), vec![assert_(s_bool(true))])],
        ),
        while_(vec![assert_(s_bool(true))], cbool(false), vec![], vec![s_int(0)], vec![assert_(s_bool(false))]),
        // A false reachable assertion must still generate a goal.
        assert_(s_bool(false)),
        ret_unit(),
    ]));
    let p = b.finish();
    makoto_validate::validate_partial(&p).unwrap();
    let sites = closed_test_sites(&p);
    let expected = [2, 3, 5, 6, 8, 9, 10];
    assert_eq!(closed_test_assertions(&p, test).unwrap(), expected);
    assert_eq!(closed_test_assertions(&p, helper), None);
    assert_eq!(sites.len(), expected.len());
    for n in expected {
        assert_eq!(sites[&format!("main::branches#s{n}.assert.1")], (test, n));
    }
    let obs = ukehi::enumerate_with(&p, Rules::V2).unwrap();
    for o in obs.list {
        assert_eq!(sites.contains_key(&o.id), o.item == "main::branches" && o.class == Class::Assert);
    }
}

#[test]
fn tests_with_ghost_proofs_effects_or_partial_execution_remain_modular() {
    let mut b = ProgramBuilder::new("unsupported");
    let yes = assert_(s_bool(true));
    let mut helper = FnBuilder::new("main", "temporary", Ty::Unit);
    helper.param("buf", Ty::Slice(Box::new(Ty::Int(IntTy::U8))), ParamMode::RefMut);
    let scratch_user = b.add_fn(helper.finish(vec![ret_unit()]));
    let mut effect = test_fn("effect");
    effect.uses(Effect::Alloc);
    b.add_fn(effect.finish(vec![call(None, scratch_user, vec![Arg::Scratch(8)]), yes.clone(), ret_unit()]));
    let mut partial = test_fn("partial_test");
    partial.partial();
    b.add_fn(partial.finish(vec![yes.clone(), ret_unit()]));
    let nested = step(GhostKind::Assert { prop: s_bool(true), hint: Hint::Auto });
    let proof = ghost(GhostKind::AssertBy { prop: s_bool(true), steps: vec![nested] });
    b.add_fn(test_fn("proof_test").finish(vec![yes.clone(), if_(cbool(false), vec![proof], vec![]), ret_unit()]));
    let recursive = b.reserve_fn();
    let mut f = test_fn("recursive");
    f.decreases(s_int(0));
    b.define_fn(recursive, f.finish(vec![if_(cbool(false), vec![call(None, recursive, vec![])], vec![]), yes, ret_unit()]));
    let p = b.finish();
    makoto_validate::validate_partial(&p).unwrap();
    assert!(closed_test_sites(&p).is_empty());
    assert!(ukehi::enumerate_with(&p, Rules::V2).unwrap().list.iter().any(|o| o.class == Class::Assert));
}

#[test]
fn even_a_dead_indirect_host_call_without_effects_excludes_the_test() {
    let mut b = ProgramBuilder::new("transitive");
    let helper = b.reserve_fn();
    let test = b.add_fn(test_fn("indirect").finish(vec![call(None, helper, vec![]), assert_(s_bool(true)), ret_unit()]));
    let wipe = b.add_intrinsic_record(Intrinsic::Host(HostOp::Wipe), &[]);
    let mut f = FnBuilder::new("main", "helper", Ty::Unit);
    let x = f.local_mut("x", Ty::Array(Box::new(Ty::Int(IntTy::U8)), 1));
    let status = f.temp(Ty::Int(IntTy::I64));
    b.define_fn(
        helper,
        f.finish(vec![
            let_(x, Rvalue::Array(vec![cint(0, IntTy::U8)])),
            if_(cbool(false), vec![call(Some(status), wipe, vec![Arg::Mut(pl(x))])], vec![]),
            ret_unit(),
        ]),
    );
    let p = b.finish();
    makoto_validate::validate_partial(&p).unwrap();
    assert!(p.func(wipe).effects.is_empty());
    assert_eq!(closed_test_assertions(&p, test), None);
}

#[test]
fn native_statement_binds_the_program_site_and_full_modular_proposition() {
    let core = "sha256:example";
    let id = "main::case#s8.assert.1";
    let original = "∀ x,\n  x = 0 → x = 0";
    let statement = closed_test_statement(core, id, original);
    assert_eq!(
        statement,
        concat!(
            r#"{"or":[{"modular":"∀ x,\n  x = 0 → x = 0"},"#,
            r#"{"all_assert_visits":{"core":"sha256:example","obligation":"main::case#s8.assert.1"}}],"profile":"makoto-linear/5"}"#,
        )
    );
    let prelude = ukehi::prelude_digest();
    let defs = ukehi::definitions_digest("");
    let goal = closed_test_digest(&prelude, &defs, &statement);
    let record = json!({"rules": 3, "prelude": prelude.to_string(), "definitions": defs.to_string(), "statement": statement});
    assert_eq!(CLOSED_TEST_RULE_VERSION, 3);
    assert_eq!(goal, digest(DigestKind::Goal, to_canonical(&record).unwrap().as_bytes()));
    assert_ne!(goal, ukehi::goal_digest_with(Rules::V2, &prelude, &defs, &statement));
    for changed in [
        closed_test_statement("sha256:other", id, original),
        closed_test_statement(core, "main::case#s9.assert.1", original),
        closed_test_statement(core, id, "False"),
    ] {
        assert_ne!(goal, closed_test_digest(&prelude, &defs, &changed));
    }
}

#[test]
fn a_callee_body_edit_moves_the_native_goal_even_when_the_modular_goal_is_identical() {
    let generate = |value| {
        let mut b = ProgramBuilder::new("body");
        let helper = b.add_fn(FnBuilder::new("main", "helper", Ty::Bool).finish(vec![ret(cbool(value))]));
        let mut t = test_fn("case");
        let x = t.temp(Ty::Bool);
        let check = assert_(t.var(x));
        b.add_fn(t.finish(vec![call(Some(x), helper, vec![]), check, ret_unit()]));
        let p = b.finish();
        let obs = ukehi::enumerate_with(&p, Rules::V2).unwrap();
        let bundle = ukehi::emit(&p, &obs).unwrap();
        let id = "main::case#s1.assert.1";
        assert!(closed_test_sites(&p).contains_key(id));
        let original = bundle.goal(id).unwrap();
        let statement = closed_test_statement(&p.digest().unwrap().to_string(), id, &original.statement);
        (original.digest, closed_test_digest(&bundle.prelude_digest, &bundle.definitions_digest, &statement))
    };
    let (before, native_before) = generate(true);
    let (after, native_after) = generate(false);
    assert_eq!(before, after);
    assert_ne!(native_before, native_after);
}

#[test]
fn mixed_reports_keep_the_modular_lean_text_and_identify_each_rules_version() {
    let mut b = ProgramBuilder::new("reports");
    let helper = b.add_fn(FnBuilder::new("main", "helper", Ty::Unit).finish(vec![assert_(s_bool(true)), ret_unit()]));
    b.add_fn(test_fn("case").finish(vec![call(None, helper, vec![]), assert_(s_bool(false)), ret_unit()]));
    let p = b.finish();
    let obs = ukehi::enumerate_with(&p, Rules::V2).unwrap();
    let mut bundle = ukehi::emit(&p, &obs).unwrap();
    let old = ukehi::proof_report(&p, &obs, &bundle, &[], None);
    assert_eq!(old["checkers"][0]["rules"], 2);
    assert!(old["obligations"][0].get("ukehi_rules").is_none());
    let original = bundle.goal_names[1].clone();
    bundle.closed_test_rules = true;
    let native = closed_test_statement(&p.digest().unwrap().to_string(), &original.id, &original.statement);
    let digest = closed_test_digest(&bundle.prelude_digest, &bundle.definitions_digest, &native);
    bundle.goal_names[1].statement = native.clone();
    bundle.goal_names[1].digest = digest;
    let text = ukehi::explain(&p, &obs, &bundle, &original.id, None).unwrap();
    assert!(text.contains("closed-test goal under Ukehi rules 3"));
    assert!(text.contains(&digest.to_string()) && text.contains(&original.digest.to_string()));
    assert!(text.contains("def G2 : Prop :=\n      False"));
    assert!(!text.contains(&native));
    let req = ukehi::ai_request(&p, &obs, &bundle, &original.id, None, None, &[]).unwrap();
    assert_eq!(req["rules"]["ukehi_rules"], 3);
    assert_eq!(req["goal"]["statement"], native);
    assert!(req["goal"]["lean_name"].is_null());
    assert_eq!(req["goal"]["modular"]["statement"], original.statement);
    assert_eq!(req["goal"]["modular"]["lean_name"], original.lean_name);
    assert_eq!(req["goal"]["modular"]["goal_digest"], original.digest.to_string());
    let report = ukehi::proof_report(&p, &obs, &bundle, &[], None);
    assert_eq!(report["checkers"][0]["rules"], 3);
    let rows = &report["obligations"];
    assert_eq!(rows[0]["ukehi_rules"], 2);
    assert_eq!(rows[0]["goal"], old["obligations"][0]["goal"]);
    assert!(rows[0].get("modular_goal_digest").is_none());
    assert_eq!(rows[1]["ukehi_rules"], 3);
    assert_eq!(rows[1]["goal"], digest.to_string());
    assert_eq!(rows[1]["modular_goal_digest"], original.digest.to_string());
}
