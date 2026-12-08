use super::*;

#[test]
fn a_worker_acceptance_requires_a_clean_exit_and_a_sorted_known_axiom_list() {
    let clean = || Output {
        ok: true,
        code: Some(0),
        stderr: vec![],
        stdout: br#"{"verdict":"accepted","axioms":["Classical.choice","Quot.sound","propext"]}"#
            .to_vec(),
    };
    assert_eq!(
        worker_result(clean()).to_json(),
        serde_json::from_slice::<Value>(&clean().stdout).unwrap()
    );
    for output in [
        Output {
            ok: false,
            code: None,
            ..clean()
        },
        Output {
            stderr: b"warning".to_vec(),
            ..clean()
        },
    ] {
        assert_eq!(worker_result(output).to_json()["code"], "W0008");
    }
    for malformed in [
        r#"{"verdict":"accepted","axioms":["propext","Quot.sound"]}"#,
        r#"{"verdict":"accepted","axioms":["propext","propext"]}"#,
        r#"{"verdict":"accepted","axioms":["unknown"]}"#,
        r#"{"verdict":"accepted","axioms":[],"extra":true}"#,
        r#"{"verdict":"accepted","axioms":null}"#,
        r#"{"verdict":"rejected","reason":42}"#,
        r#"{"verdict":"accepted""#,
    ] {
        assert_eq!(
            parse_verdict(malformed.as_bytes()).to_json()["code"],
            "W0008",
            "{malformed}"
        );
    }
    for (verdict, code) in [("rejected", "W0007"), ("inconclusive", "W0008")] {
        let input = json!({"verdict":verdict,"reason":"worker reason"});
        assert_eq!(
            parse_verdict(input.to_string().as_bytes()).to_json(),
            json!({"verdict":verdict,"reason":"worker reason","code":code})
        );
    }
}

#[test]
fn only_frontend_unsolved_goals_are_surfaced_as_notes() {
    let log = br#"non-json
{"kind":"other","data":"unsolved goals\nwrong kind"}
{"kind":"Tactic.unsolvedGoals","data":"wrong prefix"}
{"kind":"Tactic.unsolvedGoals","data":"unsolved goals\ncase left"}
{"kind":"Tactic.unsolvedGoals","data":"unsolved goals\ncase right"}"#;
    let diagnostic = producer_failure(log, true);
    assert_eq!(diagnostic.code, "W0006");
    assert_eq!(
        diagnostic.notes,
        ["unsolved goals\ncase left", "unsolved goals\ncase right"]
    );
    assert!(producer_failure(log, false).notes.is_empty());
    assert!(producer_failure(b"not supported in 0.1", false)
        .message
        .contains("declaration"));
}
