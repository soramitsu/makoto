//! Checked helper summaries are opt-in, affect every mutable post-state,
//! and must be re-established when a saved directional claim is replayed.
use super::{kamotsu, learn, report, success, Dir, Run};
use std::{fs, path::PathBuf};

const MANIFEST: &str = r#"[package]
name = "contracts"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[library]
modules = ["step"]
"#;

const COMPARE: &[&str] = &[
    "--compare",
    "--item",
    "step::exact",
    "--as",
    "step::preview",
    "--prove-refinement",
    "behavioral",
    "--predicate",
    "step::same",
];
const REPLAY: &[&str] = &["learn", "--check-refinement"];
const USE: &[&str] = &["--use-contracts"];

fn fixture(tmp: &Dir, mutable: bool, helpers: &str, left: &str, right: &str) -> PathBuf {
    let pkg = tmp.path().join("source");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(pkg.join("Kamotsu.toml"), MANIFEST).unwrap();
    let (arg, input, example) = if mutable {
        ("&mut u8", "old(x)", "0 => 0")
    } else {
        ("u8", "x", "0")
    };
    let mut src = format!("fn same(a: u8, b: u8) -> bool {{ a == b }}\n{helpers}\n");
    let mut spec = String::new();
    for (name, body) in [("exact", left), ("preview", right)] {
        let sig = format!("pub fn {name}(x: {arg}) -> u8");
        spec.push_str(&format!(
            "{sig} ensures {input} == 0 ==> result == 0;
             example {name}({example}) == 0;
             example {name}({example}) != 1;\n"
        ));
        src.push_str(&format!("{sig} {{ if x == 0 {{ return 0; }} {body} }}\n"));
    }
    fs::write(pkg.join("src/step.spec.mkt"), spec).unwrap();
    fs::write(pkg.join("src/step.mkt"), src).unwrap();
    pkg
}

fn refused(run: Run) {
    assert!(run.code != 0 && run.has_error("K0603"), "{}", run.summary());
}

#[test]
fn different_helper_sequences_need_checked_equations_and_replay_their_digests() {
    let tmp = Dir::new("summary-sequence");
    let helpers = "fn bump(x: u8) -> u8 ensures result == x +% 1 { x +% 1 }
                   fn skip(x: u8) -> u8 ensures result == x +% 2 { x +% 2 }";
    let pkg = fixture(&tmp, false, helpers, "bump(bump(x))", "skip(x)");
    refused(learn(&pkg, COMPARE, &tmp.path().join("opaque")));
    let out = tmp.path().join("proved");
    success(learn(&pkg, &[COMPARE, USE].concat(), &out));
    success(kamotsu(&out, REPLAY));
    let mut info = report(&out, "step::exact", "step::preview");
    let digests = &mut info["refinement"]["contract_digests"];
    assert_eq!(digests.as_object().unwrap().len(), 2);
    for name in ["step::bump", "step::skip"] {
        assert_eq!(digests[name].as_str().unwrap().len(), 64);
    }
    assert_ne!(digests["step::bump"], digests["step::skip"]);
    digests["step::bump"] = digests["step::skip"].clone();
    fs::write(out.join("learn.json"), info.to_string()).unwrap();
    refused(kamotsu(&out, REPLAY));
}

#[test]
fn helper_state_must_be_specified_and_match_even_when_results_agree() {
    let tmp = Dir::new("summary-state");
    let helper = "fn restore(x: &mut u8, y: u8) -> u8
                  ensures x == y ensures result == old(x) { let prior=x; x=y; prior }";
    let left = "restore(&mut x, 1)";
    let right = "let prior=x; x=1; prior";
    let args = [COMPARE, USE].concat();
    let pkg = fixture(&tmp, true, helper, left, right);
    let out = tmp.path().join("proved");
    success(learn(&pkg, &args, &out));
    success(kamotsu(&out, REPLAY));
    let changed = fixture(&tmp, true, helper, left, "let prior=x; x=2; prior");
    refused(learn(&changed, &args, &tmp.path().join("changed")));
    // Same executable as the successful case. Recovering the omitted
    // guarantee from the implementation would violate opacity.
    let weak = helper.replace("ensures x == y ", "");
    let missing = fixture(&tmp, true, &weak, left, right);
    refused(learn(&missing, &args, &tmp.path().join("weak")));
}

// Both entries return zero. The comparison must carry the loaned state
// through every iteration, including iterations preceding the last one.
fn repeat(test: &str, body: &str) -> String {
    format!(
        "let mut i = 0u8;
         while {test} invariant i <= 3 decreases 3 - i {{
             {body}
             i += 1;
         }}
         0"
    )
}

#[test]
fn opaque_loop_calls_share_results_and_writebacks_under_nested_guards() {
    let tmp = Dir::new("loop-opaque");
    // No postconditions. The token is deliberately ignored by this
    // implementation, but opacity still requires matching that input.
    let helper = "fn probe(x: &mut u8, token: u8) -> bool { x = x +% 1; x != 0 }";
    let left = repeat(
        "i < 3u8",
        "let hit = probe(&mut x, i);
         if hit {
             let again = probe(&mut x, i);
             if again { x = x +% 1; }
         } else { x = x +% 2; }",
    );
    let right = repeat(
        "i < 3u8",
        "let hit = probe(&mut x, i);
         if !hit { x = 2u8 +% x; } else {
             let again = probe(&mut x, i);
             if again { x = 1u8 +% x; }
         }",
    );
    let pkg = fixture(&tmp, true, helper, &left, &right);
    let out = tmp.path().join("proved");
    success(learn(&pkg, COMPARE, &out));
    success(kamotsu(&out, REPLAY));
    let info = report(&out, "step::exact", "step::preview");
    let proof = &info["refinement"];
    assert_eq!(proof["inductive_loops"], 1);
    assert_eq!(proof["opaque_helpers"], serde_json::json!(["step::probe"]));
    assert!(proof["matched_calls"].as_u64().unwrap() >= 2);

    let token = right.replace("again = probe(&mut x, i)", "again = probe(&mut x, i +% 1)");
    let changed = fixture(&tmp, true, helper, &left, &token);
    refused(learn(&changed, COMPARE, &tmp.path().join("wrong-argument")));

    // Reading the pre-call value instead of the writeback on just one
    // branch must fail, even though the return values remain identical.
    let stale = right
        .replace("let hit", "let prior = x; let hit")
        .replace("2u8 +% x", "2u8 +% prior");
    let changed = fixture(&tmp, true, helper, &left, &stale);
    refused(learn(&changed, COMPARE, &tmp.path().join("stale-state")));
}

#[test]
fn different_mutating_loop_calls_need_checked_writeback_equations() {
    let tmp = Dir::new("loop-writebacks");
    let helpers = "fn bump(x: &mut u8) ensures x == old(x) +% 1 { x = x +% 1; }
                   fn skip(x: &mut u8) ensures x == old(x) +% 2 { x = x +% 2; }";
    let left = repeat("i < 3u8", "bump(&mut x); bump(&mut x);");
    let right = repeat("i < 3u8", "skip(&mut x);");
    let pkg = fixture(&tmp, true, helpers, &left, &right);
    refused(learn(&pkg, COMPARE, &tmp.path().join("opaque")));
    let out = tmp.path().join("proved");
    let args = [COMPARE, USE].concat();
    success(learn(&pkg, &args, &out));
    success(kamotsu(&out, REPLAY));
    let info = report(&out, "step::exact", "step::preview");
    let proof = &info["refinement"];
    assert_eq!(proof["inductive_loops"], 1);
    let digests = &proof["contract_digests"];
    assert_eq!(digests.as_object().unwrap().len(), 2);
    assert_ne!(digests["step::bump"], digests["step::skip"]);

    // The only writes to x are through calls. Ignoring those writes when
    // collecting loop-carried slots would accept this lost increment.
    let lost = repeat("i < 3u8", "bump(&mut x);");
    let changed = fixture(&tmp, true, helpers, &left, &lost);
    refused(learn(&changed, &args, &tmp.path().join("lost-writeback")));
}

#[test]
fn checked_boolean_guard_matches_a_direct_loop_test() {
    let tmp = Dir::new("loop-guard");
    let helper = "fn running(i: u8) -> bool ensures result == (i < 3) { i < 3 }";
    let left = repeat("i < 3u8", "x = x +% 1;");
    let right = repeat("running(i)", "x = x +% 1;");
    let pkg = fixture(&tmp, true, helper, &left, &right);
    refused(learn(&pkg, COMPARE, &tmp.path().join("opaque")));
    let out = tmp.path().join("proved");
    success(learn(&pkg, &[COMPARE, USE].concat(), &out));
    success(kamotsu(&out, REPLAY));
    let info = report(&out, "step::exact", "step::preview");
    let proof = &info["refinement"];
    assert_eq!(proof["inductive_loops"], 1);
    assert_eq!(
        proof["contract_digests"]["step::running"]
            .as_str()
            .unwrap()
            .len(),
        64
    );

    // On the first test both guards are true. They must still agree after
    // an arbitrary body step, including the step that exits either loop.
    let short = repeat("i < 2u8", "x = x +% 1;");
    let changed = fixture(&tmp, true, helper, &short, &right);
    refused(learn(
        &changed,
        &[COMPARE, USE].concat(),
        &tmp.path().join("early-exit"),
    ));
}
