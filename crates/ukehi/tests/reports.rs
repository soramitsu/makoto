//! `explain`, the AI-protocol request, the provisional proof report, the name map, the
//! ledger and the digests of A1 §9.

mod common;

use makoto_base::{from_canonical, to_canonical, Digest, SourceMap, Span};
use makoto_core::*;
use makoto_validate::build::*;
use serde_json::json;
use ukehi::*;

#[test]
fn explain_and_ai_request() {
    let p = common::get_or_zero();
    let obs = enumerate(&p).unwrap();
    let b = emit(&p, &obs).unwrap();
    let id = "main::get_or_zero#s3.bounds.1";
    let text = explain(&p, &obs, &b, id, None).unwrap();
    assert!(text.starts_with("obligation main::get_or_zero#s3.bounds.1 (bounds, memory_safety)\n"), "{text}");
    assert!(text.contains("claim: index `i#1` is below the length of `a#0`"), "{text}");
    assert!(text.contains("h6: s2: branch test"), "{text}");
    assert!(text.contains("x0_a : List Int — `a`, version 0: entry value"), "{text}");
    assert!(text.contains("def G2 : Prop :=\n"), "{text}");
    assert!(explain(&p, &obs, &b, "main::nope#s0.bounds.1", None).is_none());

    let req = ai_request(&p, &obs, &b, id, None, Some("⊢ x0_i < len"), &[json!({"attempt": 1})]).unwrap();
    assert_eq!(req["protocol"], "makoto.ai_request.v0");
    assert_eq!(req["obligation"]["id"], id);
    assert_eq!(req["obligation"]["class"], "bounds");
    assert_eq!(req["goal"]["lean_name"], "MakotoPkg.Goals.G2");
    assert_eq!(req["goal"]["hypotheses"].as_array().unwrap().len(), 6);
    assert_eq!(req["residue"], "⊢ x0_i < len");
    assert_eq!(req["rules"]["assume_or_axiom_allowed"], false);
    // Canonical JSON: the request is exchanged between processes.
    to_canonical(&req).unwrap();
}

#[test]
fn ai_request_marks_the_span_and_lists_spec_functions() {
    let mut p = makoto_validate::samples::binary_search();
    let src = "fn binary_search(data: &[u32], target: u32) -> Option<usize> { let mid = lo + (hi - lo) / 2; }";
    let mut sm = SourceMap::new();
    let fid = sm.add("src/main.mkt", src);
    let f = find_fn(&p, "main", "binary_search").unwrap();
    p.fns[f.index()].span = Span::new(fid, 0, src.len() as u32);
    let obs = enumerate(&p).unwrap();
    let b = emit(&p, &obs).unwrap();
    // Give the obligation a span inside the item.
    let mut obs2 = obs.clone();
    let k = obs2.list.iter().position(|o| o.id == "main::binary_search#s7.overflow.1").unwrap();
    let lo = src.find("lo + ").unwrap() as u32;
    obs2.list[k].span = Span::new(fid, lo, lo + 18);
    let req = ai_request(&p, &obs2, &b, "main::binary_search#s7.overflow.1", Some(&sm), None, &[]).unwrap();
    assert_eq!(req["source"]["text"], "fn binary_search(data: &[u32], target: u32) -> Option<usize> { let mid = ⟦lo + (hi - lo) / 2⟧; }");
    assert_eq!(req["obligation"]["location"], "src/main.mkt:1:74");
    let inv = ai_request(&p, &obs, &b, "main::binary_search#s3.invariant_entry.1", None, None, &[]).unwrap();
    assert_eq!(inv["spec_functions"][0]["lean"], "MakotoPkg.m_main.sf_sorted");
    assert!(inv["spec_functions"][0]["definition"].as_str().unwrap().starts_with("def m_main.sf_sorted (x0_a : List Int) : Prop :=\n"));
}

#[test]
fn proof_report_preserves_obligation_order_and_the_first_verdict() {
    let p = common::assert_pair();
    let obs = enumerate(&p).unwrap();
    let b = emit(&p, &obs).unwrap();
    let first = &obs.list[0].id;
    let second = &obs.list[1].id;
    let verdicts = [
        (second.clone(), Verdict::Accepted { evidence: Digest([7; 32]), axioms: vec!["propext".into()] }),
        ("unknown".into(), Verdict::Refuted),
        (first.clone(), Verdict::Open(OpenReason::Rejected)),
        (second.clone(), Verdict::Refuted),
    ];
    let report = proof_report(&p, &obs, &b, &verdicts, None);
    let rows = &report["obligations"];
    assert_eq!(rows[0]["id"], first.as_str());
    assert_eq!(rows[0]["reason"], "rejected");
    assert_eq!(rows[1]["id"], second.as_str());
    assert_eq!(rows[1]["status"], "proved");
    assert_eq!(rows[1]["axioms"], json!(["propext"]));
    assert_eq!(report["totals"]["refuted"], 0);
    let sparse = proof_report(&p, &obs, &b, &verdicts[..1], None);
    assert_eq!(sparse["obligations"][0]["reason"], "no_evidence");
    assert_eq!(sparse["obligations"][1], rows[1]);
}

#[test]
fn proof_report_derives_assumed_from_the_ledger() {
    // `helper` contains an `assume`; `op` calls `helper`; `uses_axiom` calls an axiom.
    let mut pb = ProgramBuilder::new("ledger_demo");
    let mut ax = LemmaBuilder::new("main", "ax");
    ax.ensures(s_bool(true));
    let ax = pb.add_lemma(ax.finish(None));
    let h = FnBuilder::new("main", "helper", Ty::Unit);
    let hid = pb.add_fn(h.finish(vec![ghost(GhostKind::Assume { prop: s_bool(true) }), assert_(s_bool(true)), ret_unit()]));
    let op = FnBuilder::new("main", "op", Ty::Unit).finish(vec![call(None, hid, vec![]), assert_(s_bool(true)), ret_unit()]);
    pb.add_fn(op);
    let ua = FnBuilder::new("main", "uses_axiom", Ty::Unit).finish(vec![ghost(GhostKind::LemmaCall { lemma: ax, args: vec![] }), assert_(s_bool(true)), ret_unit()]);
    pb.add_fn(ua);
    let other = FnBuilder::new("main", "clean", Ty::Unit).finish(vec![assert_(s_bool(true)), ret_unit()]);
    pb.add_fn(other);
    let p = common::finish(pb);
    let obs = enumerate(&p).unwrap();
    let ledger: Vec<(&str, &str)> = obs.ledger.iter().map(|e| (e.kind.as_str(), e.id.as_str())).collect();
    assert_eq!(ledger, [("axiom", "main::ax"), ("assume", "main::helper#s0")]);
    let deps = |item: &str| obs.list.iter().find(|o| o.item == item).unwrap().depends_on.clone();
    assert_eq!(deps("main::helper"), ["main::helper#s0"]);
    assert_eq!(deps("main::op"), ["main::helper#s0"]);
    assert_eq!(deps("main::uses_axiom"), ["main::ax"]);
    assert!(deps("main::clean").is_empty());
    // The `assert true` after `assume true` keeps the assumption as a hypothesis `True`.
    let b = emit(&p, &obs).unwrap();
    assert_eq!(b.goal("main::helper#s1.assert.1").unwrap().statement, "(h1 : True) →\nTrue");

    let ev = Digest([9; 32]);
    let verdicts: Vec<(String, Verdict)> = obs
        .list
        .iter()
        .map(|o| (o.id.clone(), Verdict::Accepted { evidence: ev, axioms: vec!["propext".into()] }))
        .collect();
    let r = proof_report(&p, &obs, &b, &verdicts, None);
    assert_eq!(r["schema"], "makoto.proof_report.v0");
    assert_eq!(r["subject"]["kind"], "makoto_package");
    assert_eq!(r["totals"]["assumed"], 3);
    assert_eq!(r["totals"]["proved"], 1);
    assert_eq!(r["totals"]["open"], 0);
    let clean = r["obligations"].as_array().unwrap().iter().find(|o| o["id"] == "main::clean#s0.assert.1").unwrap();
    assert_eq!(clean["status"], "proved");
    assert_eq!(clean["evidence"], ev.to_string());
    let none = proof_report(&p, &obs, &b, &[], None);
    assert_eq!(none["totals"]["open"], 4);
    assert_eq!(none["obligations"][0]["reason"], "no_evidence");
    assert_eq!(none["assumptions"].as_array().unwrap().len(), 2);
    to_canonical(&r).unwrap();
}

#[test]
fn name_map_and_digests() {
    let p = makoto_validate::samples::aggregates();
    let obs = enumerate(&p).unwrap();
    let b = emit(&p, &obs).unwrap();
    let j = b.names.to_json();
    let text = to_canonical(&j).unwrap();
    from_canonical(&text).unwrap();
    assert!(b.names.globals.contains(&("MakotoPkg.m_main.T_Point.f_x".into(), "main::Point.x".into())));
    assert!(b.names.globals.contains(&("MakotoPkg.m_main.T_Color.v_Blue".into(), "main::Color::Blue".into())));
    let g = &b.names.goals[0];
    assert_eq!(g.lean_name, "MakotoPkg.Goals.G1");
    assert_eq!(g.binders[0].0, "x0_p");
    // Definitions digest, goal digest and base digest are domain-separated and stable.
    assert_eq!(b.definitions_digest, definitions_digest(&b.defs));
    assert_eq!(b.prelude_digest, prelude_digest());
    assert_eq!(prelude_digest(), prelude_digest_of(PRELUDE_LEAN.as_bytes()));
    let k = Digest([3; 32]);
    let support = vec![("Makoto.Proof.Termination".to_string(), support_digest(b"x"))];
    let base = base_digest(&k, &support, &b.prelude_digest, &b.definitions_digest, &b.goal_digests());
    assert_eq!(base, base_digest(&k, &support, &b.prelude_digest, &b.definitions_digest, &b.goal_digests()));
    let mut other = b.goal_digests();
    other.swap(0, 1);
    assert_ne!(base, base_digest(&k, &support, &b.prelude_digest, &b.definitions_digest, &other));
    assert_ne!(base, base_digest(&Digest([4; 32]), &support, &b.prelude_digest, &b.definitions_digest, &b.goal_digests()));
    // A known vector: the goal digest of the statement `True` under fixed inputs.
    let d = goal_digest(&Digest([0; 32]), &Digest([0; 32]), "True");
    let pre = format!(
        "{{\"definitions\":\"{}\",\"prelude\":\"{}\",\"rules\":1,\"statement\":\"True\"}}",
        Digest([0; 32]),
        Digest([0; 32])
    );
    assert_eq!(d, makoto_base::digest(makoto_base::DigestKind::Goal, pre.as_bytes()));
}

#[test]
fn identifiers_outside_the_alphabet_are_rejected() {
    let mut p = common::get_or_zero();
    let f = find_fn(&p, "main", "get_or_zero").unwrap();
    p.fns[f.index()].locals[0].origin = LocalOrigin::Source { name: "a-b".into(), shadow: 0 };
    let r = enumerate(&p);
    // The validator or Ukehi rejects it; Ukehi never emits such a name.
    let diags = r.expect_err("a bad identifier must be rejected");
    assert!(!diags.is_empty());
}
