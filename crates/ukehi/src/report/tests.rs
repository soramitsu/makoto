use super::*;
use crate::{
    default_script, emit, enumerate, parse_proof_file, rewrite_digest, write_proof_file,
    ProofStore, ScriptState,
};
use makoto_front::{check_package, source_map, Options};

const SOURCE: &str = r#"spec fn previous(n: int) -> int { n - 1 }
spec fn positive(n: int) -> bool { n > 0 }
spec fn unused(n: int) -> int { n }

fn check(n: u8) {
    assume positive(n as int);
    // 日本語
    assert previous(n as int) >= 0 by arith;
    assert previous(n as int) < n as int by unfold(previous);
}
fn main() { assert true; assert false; assert true; }
"#;

fn generate(source: &str) -> (Program, SourceMap, Obligations, LeanBundle) {
    let files = [("src/main.mkt", source.as_bytes())];
    let sources = source_map(&files);
    let p = check_package(
        &files,
        &Options {
            package: "reports".into(),
            granted: None,
        },
    )
    .unwrap_or_else(|ds| panic!("{}", ds.render(&sources)))
    .program;
    let obs = enumerate(&p).unwrap();
    let bundle = emit(&p, &obs).unwrap();
    (p, sources, obs, bundle)
}

#[test]
fn explanation_request_and_report_agree_on_the_conditional_goal() {
    let (p, sources, obs, bundle) = generate(SOURCE);
    let [first, second, proved, refuted, missing] = obs.list.as_slice() else {
        panic!("{obs:?}")
    };
    let [ledger] = obs.ledger.as_slice() else {
        panic!("{obs:?}")
    };
    let g = bundle.goal(&second.id).unwrap();
    let history = [json!({"attempt":"omega", "remaining":1})];
    let request = ai_request(
        &p,
        &obs,
        &bundle,
        &second.id,
        Some(&sources),
        Some("still open"),
        &history,
    )
    .unwrap();
    assert_eq!(request["source"]["location"], "src/main.mkt:5:1");
    assert_eq!(request["obligation"]["location"], "src/main.mkt:9:5");
    assert!(request["source"]["text"]
        .as_str()
        .unwrap()
        .contains("⟦assert previous(n as int) < n as int by unfold(previous);⟧"));
    assert_eq!(request["obligation"]["depends_on"], json!([ledger.id]));
    assert_eq!(request["goal"]["statement"], g.statement);
    assert_eq!(request["history"], json!(history));
    assert_eq!(request["residue"], "still open");
    // Collect dependencies from earlier facts as well as the claim, in first-use order.
    let functions = request["spec_functions"].as_array().unwrap();
    assert_eq!(functions.len(), 2);
    for (entry, name) in functions.iter().zip(["positive", "previous"]) {
        assert_eq!(entry["source"], format!("main::{name}"));
        assert!(entry["definition"]
            .as_str()
            .unwrap()
            .starts_with(&format!("def m_main.sf_{name} ")));
    }
    let text = explain(&p, &obs, &bundle, &second.id, Some(&sources)).unwrap();
    for field in [
        &second.id,
        &ledger.id,
        &g.digest.to_string(),
        &sources.location(second.span),
    ] {
        assert!(text.contains(field), "{text}");
    }
    let raw = ai_request(&p, &obs, &bundle, &second.id, None, None, &[]).unwrap();
    assert!(raw["source"]["text"].is_null());
    assert_eq!(
        raw["obligation"]["location"],
        format!("src/main.mkt@{}", second.span.lo)
    );

    let accepted = Verdict::Accepted {
        evidence: Digest([7; 32]),
        axioms: vec![],
    };
    let verdicts = [
        (refuted.id.clone(), Verdict::Refuted),
        (proved.id.clone(), accepted.clone()),
        (second.id.clone(), Verdict::Open(OpenReason::Rejected)),
        (first.id.clone(), accepted),
    ];
    let report = proof_report(&p, &obs, &bundle, &verdicts, Some(&sources));
    assert_eq!(
        report["totals"],
        json!({"proved":1, "assumed":1, "open":2, "refuted":1, "total":5})
    );
    assert_eq!(report["units"][0]["assumed"], 1);
    assert_eq!(report["units"][1]["proved"], 1);
    assert_eq!(report["assumptions"][0]["id"], ledger.id);
    let rows = &report["obligations"];
    assert_eq!(rows[0]["status"], "assumed");
    assert_eq!(rows[0]["assumptions"], json!([ledger.id]));
    assert_eq!(rows[1]["goal"], request["obligation"]["goal_digest"]);
    assert_eq!(rows[1]["location"], request["obligation"]["location"]);
    assert_eq!(rows[1]["reason"], "rejected");
    assert_eq!(rows[4]["id"], missing.id);
    assert_eq!(rows[4]["reason"], "no_evidence");
    assert_eq!(closed_claim_text(refuted).as_deref(), Some("False"));
    assert!(closed_claim_text(second).is_none());
}

#[test]
fn editing_one_assertion_stales_just_its_script_even_with_mixed_line_endings() {
    let (p, _, obs, before) = generate(SOURCE);
    let entries = obs
        .list
        .iter()
        .filter(|o| o.item == "main::check")
        .map(|o| {
            (
                o.id.clone(),
                before.goal(&o.id).unwrap().digest,
                default_script(&p, o),
            )
        })
        .collect::<Vec<_>>();
    let [(unchanged, _, _), (changed, recorded, _)] = entries.as_slice() else {
        panic!("{entries:?}")
    };
    let text = format!(
        "-- Previous digest {recorded}\n{}",
        write_proof_file(&entries).replace('\n', "\r\n")
    );
    let (_, _, edited, after) =
        generate(&SOURCE.replace("< n as int by unfold", "<= n as int by unfold"));
    let store = |text| {
        let file = parse_proof_file("proofs/main/check.proof", text).unwrap();
        ProofStore::new(vec![file], &edited).unwrap()
    };
    let stale = store(&text);
    let current = after.goal(changed).unwrap().digest;
    assert_ne!(*recorded, current);
    assert_eq!(stale.state(unchanged, &after), Some(ScriptState::Current));
    assert_eq!(
        stale.stale(&after),
        [(
            changed.clone(),
            ScriptState::Stale {
                recorded: *recorded,
                current
            }
        )]
    );
    assert!(rewrite_digest(&text, "missing", &current).is_none());
    let updated = rewrite_digest(&text, changed, &current).unwrap();
    assert_eq!(
        updated,
        text.replace(
            &format!("{changed} {recorded}"),
            &format!("{changed} {current}")
        )
    );
    let fresh = store(&updated);
    assert!(fresh.stale(&after).is_empty());
    assert_eq!(
        fresh.lookup(changed).unwrap().script_digest,
        stale.lookup(changed).unwrap().script_digest
    );
}
