//! Symbolic stop functions and replayable proofs for dependent loops.
use super::function::{compare, fixture};
use super::{edit, kamotsu, learn, report, shapes::check_native, success, Dir};
use serde_json::json;
use std::fs;

#[test]
fn unseen_contexts_and_strict_proofs_both_gate_native_selection() {
    for (name, item, target, arch, width, rows, cases, weights, offset) in [
        (
            "graph",
            "flow::incoming",
            "flow::amounts",
            "gnn",
            "1",
            5275,
            352,
            vec![2],
            257,
        ),
        (
            "tree",
            "tree::labels",
            "tree::both",
            "fold",
            "2",
            10107,
            144,
            vec![3, 2],
            263,
        ),
    ] {
        let tmp = Dir::new(name);
        let pkg = fixture(&tmp, &format!("generalize-{name}"));
        for scope in ["domain.json", "all"] {
            let out = tmp.path().join(scope);
            let mut options = vec![
                "--item",
                item,
                "--as",
                target,
                "--architecture",
                arch,
                "--hidden-width",
                width,
                "--inputs",
                "inputs.json",
                "--output-length",
                "generalize",
                "--selection",
                "native",
                "--max-error",
                "0",
                "--prove-equivalent",
                scope,
            ];
            if name == "graph" {
                options.extend(["--hops", "1"]);
            }
            success(learn(&pkg, &options, &out));
            let info = report(&out, item, target);
            let accepted = check_native(&info);
            let model = &info["model"];
            assert_eq!(model["output_length"], "generalize");
            assert_eq!(model["function"]["symbolic"], true);
            let mut rule = json!({"test":{"op":"deadline","context":weights,
                "row":vec![0;weights.len()],"offset":offset},"yes":true,"no":false});
            if name == "graph" {
                rule = json!({"test":{"op":"modulo","feature":{"channel":0},
                    "modulus":7,"remainder":3},"yes":true,"no":rule});
            }
            assert_eq!(model["function"]["tree"], rule);
            assert_eq!(info["validation"]["output_rows"], rows);
            let proof = &info["equivalence"];
            if scope == "all" {
                assert_eq!(proof["method"], "core-identity-v1");
                assert_eq!(accepted, 1);
                let fast = &info["attempts"][0];
                assert_eq!(fast["accepted"], false);
                assert!(fast.get("native").is_none());
            } else {
                assert_eq!(proof["method"], "exhaustive-interpreter-v1");
                assert_eq!(proof["inputs"], cases);
                assert_eq!(accepted, 2);
            }
            success(kamotsu(&out, &["learn", "--check-equivalence"]));
        }
    }
}

#[test]
fn a_rule_that_only_fits_even_training_totals_cannot_pass_the_held_out_domain() {
    let tmp = Dir::new("unseen");
    let pkg = fixture(&tmp, "generalize-graph");
    edit(
        &pkg.join("src/flow.mkt"),
        "let halt = if (a %",
        "let halt = if a == 1u8 { true } else if (a %",
    );
    let out = tmp.path().join("bad");
    let run = learn(
        &pkg,
        &[
            "--item",
            "flow::incoming",
            "--as",
            "flow::amounts",
            "--architecture",
            "gnn",
            "--hops",
            "1",
            "--hidden-width",
            "1",
            "--output-length",
            "generalize",
            "--inputs",
            "inputs.json",
            "--max-error",
            "0",
            "--prove-equivalent",
            "domain.json",
        ],
        &out,
    );
    assert_ne!(run.code, 0);
    assert!(
        run.summary().contains("equivalence counterexample"),
        "{}\n{}",
        run.summary(),
        run.stderr
    );
    assert!(!out.exists());
}

#[test]
fn replay_rederives_the_dependence_from_core() {
    let tmp = Dir::new("dependent");
    let pkg = fixture(&tmp, "dependent-fusion");
    let out = tmp.path().join("checked");
    success(compare(&pkg, "pairs::split", "pairs::joined", "all", &out));
    let mut info = report(&out, "pairs::split", "pairs::joined");
    let proof = &mut info["equivalence"];
    assert_eq!(proof["method"], "core-dependent-fusion-v1");
    let fusion = &mut proof["teacher_fusions"][0];
    assert_eq!(fusion["depth"], 2);
    assert_eq!(fusion["dependencies"], 1);
    success(kamotsu(&out, &["learn", "--check-equivalence"]));
    fusion["dependencies"] = json!(0);
    fs::write(out.join("learn.json"), serde_json::to_vec(&info).unwrap()).unwrap();
    let run = kamotsu(&out, &["learn", "--check-equivalence"]);
    assert_ne!(run.code, 0);
    assert!(run.summary().contains("differs from recomputation"));
}
