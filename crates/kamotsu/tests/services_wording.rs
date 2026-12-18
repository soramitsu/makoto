//! Services release claims (ch. 09 §7 item 14, ch. 00 §3, ch. 05 §11.5).
//! Check the actual status lines of both commands, independently of the Ofuda fields.

mod common;
mod services_common;

use common::*;
use serde_json::{json, Value};
use services_common::{k, package_copy};
use std::path::Path;

fn status(run: &Run) -> String {
    run.messages
        .iter()
        .filter(|m| m["kind"] == "status")
        .map(|m| m["message"].as_str().unwrap().to_lowercase())
        .collect::<Vec<_>>()
        .join("\n")
}

fn check_claim(command: &str, wording: &str, partial: bool) {
    for required in [
        "native code generated (trusted back end, stage s0)",
        "checked against its specification",
        "trusted base",
        "assumptions",
        "monomorphiser",
        "closure conversion",
        "drop elaboration",
        "intrinsic contracts",
        "unreviewed local rehearsal",
    ] {
        assert!(
            wording.contains(required),
            "{command} omitted {required:?}\n{wording}"
        );
    }
    for claim in [
        "native code verified",
        "native code validated",
        "verified native code",
        "validated native code",
    ] {
        assert!(
            !wording.contains(claim),
            "{command} overstated S0 assurance\n{wording}"
        );
    }
    if partial {
        assert!(
            wording.contains("runtime components"),
            "{command}\n{wording}"
        );
        assert!(
            wording.contains("partially correct: termination not proved"),
            "{command}\n{wording}"
        );
    } else {
        assert!(
            !wording.contains("partially correct") && !wording.contains("termination not proved"),
            "{command}\n{wording}"
        );
    }
}

fn release_and_verify(partial: bool) {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/services_gate/gate");
    let d = package_copy(&src, "services-wording");
    let pkg = d.path();
    if !partial {
        // Same policy permits partial code, but this entry point is total.
        std::fs::write(
            pkg.join("src/main.mkt"),
            "mod selection;\nfn main() -> u8 { if selection::accepts(1u8) { 0 } else { 1 } }\n",
        )
        .unwrap();
    }
    let build = k(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(build.code, 0, "{}", build.summary());
    let (certificate, artifact) = released_executable(pkg, "gate");
    let ofuda: Value = serde_json::from_slice(&std::fs::read(&certificate).unwrap()).unwrap();
    assert_eq!(ofuda["stage"], "S0");
    assert_eq!(ofuda["entry_points"], json!(["main::main"]));
    assert_eq!(
        ofuda["partial"]
            .as_array()
            .unwrap()
            .contains(&json!("main::main")),
        partial
    );
    if partial {
        assert!(!ofuda["runtime"]["components"]
            .as_array()
            .unwrap()
            .is_empty());
        assert!(!ofuda["intrinsics"].as_array().unwrap().is_empty());
    }
    let verify = |policy| {
        k(
            pkg,
            &[
                "verify",
                "--unreviewed",
                "--policy",
                policy,
                certificate.to_str().unwrap(),
                artifact.to_str().unwrap(),
            ],
        )
    };
    let accepted = verify("Kotowari.toml");
    assert_eq!(accepted.code, 0, "{}", accepted.summary());
    assert!(accepted
        .messages
        .iter()
        .any(|m| m["kind"] == "verify" && m["outcome"] == "accepted"));
    if partial {
        let policy = std::fs::read_to_string(pkg.join("Kotowari.toml")).unwrap();
        std::fs::write(
            pkg.join("deny.toml"),
            policy.replace("allow_partial = true", "allow_partial = false"),
        )
        .unwrap();
        let refused = verify("deny.toml");
        assert_eq!(refused.code, 1, "{}", refused.summary());
        assert!(refused.messages.iter().any(|m| {
            m["kind"] == "diagnostic"
                && m["code"] == "O0922"
                && m["message"].as_str().unwrap().contains("main::main")
        }));
        let wording = status(&refused);
        assert!(
            !wording.contains("checked against its specification")
                && !wording.contains("partially correct"),
            "{wording}"
        );
    }
    for (command, run) in [("build --release", &build), ("verify", &accepted)] {
        let wording = status(run);
        check_claim(command, &wording, partial);
        if partial {
            assert!(wording
                .lines()
                .any(|line| { line.contains("main::main") && line.contains("partially correct") }));
        }
        if let Some(components) = ofuda["runtime"]["components"].as_array() {
            for component in components {
                let id = component["id"].as_str().unwrap();
                assert!(wording.contains(id), "{command} omitted {id}");
            }
        }
    }
}

#[test]
#[ignore = "requires the host native release tools for the services runtime"]
fn partial_entry_disclaims_termination_on_release_and_verification() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    release_and_verify(true);
}

#[test]
#[ignore = "requires the host native release tools"]
fn total_entry_reports_the_checked_specification_without_a_partial_warning() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    release_and_verify(false);
}

#[test]
fn wording_qualifications_require_native_tools() {
    assert_qualifications(
        &[
            "partial_entry_disclaims_termination_on_release_and_verification",
            "total_entry_reports_the_checked_specification_without_a_partial_warning",
        ],
        &[&NATIVE_RELEASE_TOOLS],
    );
}
