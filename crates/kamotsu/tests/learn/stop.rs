//! A learned stop test is evaluated before emitting, up to a hard step limit.
use super::shapes::check_native;
use super::{copy_package, edit, kamotsu, learn, repo, report, same_file, success, Dir, Run};
use serde_json::{json, Value};
use std::{fs, path::Path};

const REPLAY: &[&str] = &["learn", "--check-equivalence"];

fn names(kind: &str) -> (&'static str, &'static str, &'static str) {
    match kind {
        "graph" => ("flow::incoming", "flow::amounts", "1"),
        "tree" => ("tree::labels", "tree::both", "2"),
        _ => unreachable!(),
    }
}

fn fit(pkg: &Path, kind: &str, scope: &str, out: &Path) -> Run {
    let (item, target, width) = names(kind);
    let mut args = vec![
        "--item",
        item,
        "--as",
        target,
        "--hidden-width",
        width,
        "--max-error",
        "0",
        "--selection",
        "native",
        "--output-length",
        "stop",
        "--inputs",
        "inputs.json",
        "--prove-equivalent",
        scope,
    ];
    if kind == "graph" {
        args.extend(["--architecture", "gnn", "--hops", "1"]);
    } else {
        args.extend(["--architecture", "fold"]);
    }
    learn(pkg, &args, out)
}

fn checked(kind: &str, scope: &str, out: &Path) -> Value {
    let pkg = repo().join(format!("examples/learn-stop-{kind}"));
    success(fit(&pkg, kind, scope, out));
    let (item, target, _) = names(kind);
    let module = item.split_once("::").unwrap().0;
    same_file(&pkg, out, "Kamotsu.toml");
    same_file(&pkg, out, &format!("src/{module}.spec.mkt"));
    let info = report(out, item, target);
    assert_eq!(info["proof"]["assumptions"], 0);
    let (rhs, transition, rows, channels) = if kind == "graph" {
        (
            json!({"constant":3}),
            json!([{"weights":[0,1,0],"bias":-1}]),
            603,
            1,
        )
    } else {
        (
            json!({"channel":1}),
            json!([{"weights":[0,0,1,0,0],"bias":-1}, {"weights":[0,0,0,1,0],"bias":1}]),
            179,
            2,
        )
    };
    let model = &info["model"];
    assert_eq!(model["output_length"], "stop");
    assert_eq!(model["output_scope"], "sequence");
    assert_eq!(model["output_channels"], channels);
    assert_eq!(
        model["stop"],
        json!({"channel":0,"op":"<=","rhs":rhs,"before_emit":true,"limit":"steps"})
    );
    assert!(model.get("count").is_none());
    let decoder = &model["decoder"];
    assert_eq!(decoder["kind"], "autoregressive");
    assert_eq!(decoder["index"], "low-byte");
    assert_eq!(decoder.get("limit"), Some(&Value::Null));
    assert!(decoder.get("length").is_none());
    assert_eq!(decoder["transition"], transition);
    let validation = &info["validation"];
    assert_eq!(validation["exact"], 20);
    assert_eq!(validation["exact_lengths"], 20);
    assert_eq!(validation["empty_outputs"], 6);
    assert_eq!(validation["output_rows"], rows);
    assert_eq!(validation["exact_coordinates"], rows * channels);
    let run = kamotsu(out, REPLAY);
    assert_eq!(
        run.record("equivalence").unwrap()["equivalence"],
        info["equivalence"]
    );
    success(run);
    info
}

fn refused(run: Run, reason: &str) {
    assert_ne!(run.code, 0);
    assert!(run.summary().contains(reason), "{}", run.summary());
}

#[test]
fn stopping_rules_match_unseen_inputs_and_native_selection_respects_the_proof() {
    let tmp = Dir::new("stop-finite");
    for (kind, inputs, rows, width) in [("graph", 1044, 19361, 1), ("tree", 1584, 10517, 2)] {
        let out = tmp.path().join(kind);
        let mut info = checked(kind, "domain.json", &out);
        assert_eq!(check_native(&info), 2);
        let proof = &info["equivalence"];
        assert_eq!(proof["method"], "exhaustive-interpreter-v1");
        assert_eq!(proof["domain"]["steps"], json!([0, 1, 257]));
        assert_eq!(proof["inputs"], inputs);
        assert_eq!(proof["output_rows"], rows);
        assert_eq!(proof["coordinates"], rows * width);
        // Preserve the number of inputs but change the natural stopping lengths.
        info["equivalence"]["domain"]["steps"][2] = json!(2);
        fs::write(out.join("learn.json"), serde_json::to_vec(&info).unwrap()).unwrap();
        refused(kamotsu(&out, REPLAY), "proof differs from recomputation");
    }
}

#[test]
fn loop_proofs_replay_unrolling_and_peeling_and_reject_forged_counts() {
    let tmp = Dir::new("stop-loop");
    for (kind, unrolls, peels) in [("graph", 1, 0), ("tree", 0, 1)] {
        let out = tmp.path().join(kind);
        let mut info = checked(kind, "all", &out);
        assert_eq!(check_native(&info), 1);
        let proof = &info["equivalence"];
        assert_eq!(proof["domain"], "all");
        assert_eq!(proof["method"], "core-loop-v1");
        assert_ne!(proof["teacher_digest"], proof["candidate_digest"]);
        assert_eq!(proof["teacher_unrolls"], unrolls);
        assert_eq!(proof["teacher_peels"], peels);
        assert_eq!(proof["candidate_unrolls"], 0);
        assert_eq!(proof["candidate_peels"], 0);
        info["equivalence"]["teacher_unrolls"] = json!(unrolls + 1);
        fs::write(out.join("learn.json"), serde_json::to_vec(&info).unwrap()).unwrap();
        refused(kamotsu(&out, REPLAY), "proof differs from recomputation");
    }
}

#[test]
fn a_fault_in_only_the_second_copy_blocks_both_proofs() {
    let tmp = Dir::new("stop-wrong-copy");
    let src = repo().join("examples/learn-stop-graph");
    let pkg = tmp.path().join("changed");
    fs::create_dir(&pkg).unwrap();
    copy_package(&src, &pkg);
    fs::copy(src.join("inputs.json"), pkg.join("inputs.json")).unwrap();
    // No training limit equals 511. An equivalence checker that discarded
    // the second loop body without comparing it would miss the early exit.
    edit(
        &pkg.join("src/flow.mkt"),
        "if k < limit {",
        "if k < limit {\n            if limit == 511 {\n                return vec_new();\n            }",
    );
    fs::write(
        pkg.join("domain.json"),
        json!({"kind":"graph","max_nodes":1,"max_edges":1,"values":[8],"steps":[511]}).to_string(),
    )
    .unwrap();
    for (scope, reason) in [
        ("all", "executable Core differs"),
        ("domain.json", "equivalence counterexample"),
    ] {
        let out = tmp.path().join("never");
        refused(fit(&pkg, "graph", scope, &out), reason);
        assert!(!out.exists());
    }
}

#[test]
fn a_rising_byte_can_stop_at_the_graph_context_without_a_steps_argument() {
    let tmp = Dir::new("stop-context");
    let pkg = tmp.path().join("teacher");
    fs::create_dir(&pkg).unwrap();
    copy_package(&repo().join("examples/learn-stop-graph"), &pkg);
    // Sum the messages using the original encoder and count up to that
    // sum. The only signal for the hidden threshold is where each list ends.
    let body = pkg.join("src/flow.mkt");
    let text = fs::read_to_string(&body)
        .unwrap()
        .replace(", steps: usize", "")
        .replace(", steps)", ")")
        .replace("let limit = steps;", "let limit = 4096usize;")
        .replace("let mut a = total;", "let mut a = 0u8;")
        .replace("a <= 3", "a >= total")
        .replace(
            "if a > 0 { a - 1 } else { 0u8 }",
            "if a < 255 { a + 1 } else { 255u8 }",
        );
    fs::write(body, text).unwrap();
    let mut spec = String::new();
    for name in ["incoming", "amounts"] {
        spec += &format!(
            "pub fn {name}(x:&[u8],src:&[u32],dst:&[u32]) -> Vec<u8>
            uses alloc ensures x.len() == 0 ==> result.len() == 0;
            example {name}([3],[0],[0]) admits [0,1,2];
            example {name}([],[],[]) forbids [0];\n"
        );
    }
    fs::write(pkg.join("src/flow.spec.mkt"), spec).unwrap();
    let cases = json!([
        {"nodes":[5],"edges":[]},{"nodes":[0],"edges":[[0,0]]},
        {"nodes":[2],"edges":[[0,0]]},{"nodes":[7],"edges":[[0,0]]},
        {"nodes":[2,3],"edges":[[0,1],[0,1],[1,1]]},
        {"nodes":[19,4],"edges":[[1,0]]}
    ]);
    let domain = json!({"kind":"graph","max_nodes":2,"max_edges":1,"values":[0,1,9,255]});
    fs::write(pkg.join("inputs.json"), cases.to_string()).unwrap();
    fs::write(pkg.join("domain.json"), domain.to_string()).unwrap();
    let out = tmp.path().join("out");
    success(fit(&pkg, "graph", "domain.json", &out));
    let info = report(&out, "flow::incoming", "flow::amounts");
    assert_eq!(check_native(&info), 2);
    assert_eq!(
        info["model"]["stop"],
        json!({"channel":0,"op":">=","rhs":{"context":0},"before_emit":true,"limit":4096})
    );
    assert_eq!(info["equivalence"]["domain"], domain);
    success(kamotsu(&out, REPLAY));
}

#[test]
fn capped_prefixes_alone_cannot_identify_a_stop() {
    let tmp = Dir::new("stop-capped");
    let pkg = tmp.path().join("teacher");
    fs::create_dir(&pkg).unwrap();
    copy_package(&repo().join("examples/learn-stop-graph"), &pkg);
    let cases = [0, 1, 2, 3, 5].map(|n| json!({"nodes":[20],"edges":[[0,0]],"steps":n}));
    fs::write(pkg.join("inputs.json"), serde_json::to_vec(&cases).unwrap()).unwrap();
    let out = tmp.path().join("out");
    refused(
        fit(&pkg, "graph", "all", &out),
        "ends before its safety limit",
    );
    assert!(!out.exists());
}

#[test]
fn a_cyclic_decoder_reserves_only_for_accepted_rows_and_propagates_failure() {
    use super::shapes::array;
    use makoto_core::{
        FnId,
        IntTy::{Usize, U32, U8},
        QName,
    };
    use makoto_interp::{AllocFailure, Interpreter, Outcome, Value};

    let tmp = Dir::new("stop-repeat");
    let pkg = tmp.path().join("input");
    fs::create_dir(&pkg).unwrap();
    copy_package(&repo().join("examples/learn-stop-graph"), &pkg);
    let mut spec = String::new();
    for name in ["incoming", "amounts"] {
        spec += &format!(
            "pub fn {name}(x:&[u8],src:&[u32],dst:&[u32],steps:usize) -> Result<Vec<u8>,AllocError>
            uses alloc ensures x.len()==0 ==> is_ok(result);
            example {name}([2,3],[],[],2) admits Ok([5,5]);
            example {name}([],[],[],4) forbids Err(AllocError);\n"
        );
    }
    fs::write(pkg.join("src/flow.spec.mkt"), spec).unwrap();
    fs::write(
        pkg.join("src/flow.mkt"),
        r#"
pub fn incoming(x:&[u8],src:&[u32],dst:&[u32],steps:usize) -> Result<Vec<u8>,AllocError> {
    let mut out:Vec<u8> = vec_new();
    if x.len()==0 { return Ok(out); }
    let mut total=0u8;
    let mut i=0usize;
    while i<x.len() invariant i<=x.len() decreases x.len()-i {
        let t=(total as u16)+(x[i] as u16);
        total=if t>255 {255u8} else {t as u8};
        i=i+1;
    }
    let mut k=0usize;
    while k<steps invariant k<=steps decreases steps-k {
        if total<=3 { return Ok(out); }
        let ready=vec_try_reserve(&mut out,1);
        if !ready { return Err(AllocError); }
        vec_push(&mut out,total);
        k=k+1;
    }
    Ok(out)
}
pub fn amounts(x:&[u8],src:&[u32],dst:&[u32],steps:usize) -> Result<Vec<u8>,AllocError> {
    incoming(&x,&src,&dst,steps)
}"#,
    )
    .unwrap();
    let cases = [(0, 2), (3, 5), (4, 3), (9, 8), (11, 2), (250, 10)]
        .map(|(x, n)| json!({"nodes":[x],"edges":[],"steps":n}));
    fs::write(pkg.join("inputs.json"), serde_json::to_vec(&cases).unwrap()).unwrap();
    let domain =
        json!({"kind":"graph","max_nodes":2,"max_edges":0,"values":[1,2,3,255],"steps":[0,1,257]});
    fs::write(pkg.join("domain.json"), domain.to_string()).unwrap();
    let out = tmp.path().join("output");
    success(fit(&pkg, "graph", "domain.json", &out));
    let info = report(&out, "flow::incoming", "flow::amounts");
    assert_eq!(info["model"]["stop"]["rhs"], json!({"constant":3}));
    assert_eq!(info["equivalence"]["inputs"], 60);
    success(kamotsu(&out, REPLAY));
    let lib = kamotsu::load(&out).unwrap();
    let p = lib.program();
    let id = FnId(
        p.fns
            .iter()
            .position(|f| f.name == QName::new("flow", "amounts"))
            .unwrap() as u32,
    );
    for (x, n, allocs, variant) in [(3, usize::MAX, 0, 0), (7, 0, 0, 0), (7, usize::MAX, 1, 1)] {
        let args = [
            array(&[x], U8),
            array(&[], U32),
            array(&[], U32),
            Value::int(n as i128, Usize),
        ];
        let run = Interpreter::new(p)
            .unwrap()
            .with_alloc_failure(AllocFailure::At(0))
            .run_function(id, &args, &[], &mut std::io::sink())
            .unwrap();
        assert!(run.contracts_ok() && run.unknown.is_empty());
        assert_eq!(run.allocations, allocs);
        assert!(matches!(run.outcome,Outcome::Returned(Value::Variant(_,v,_)) if v == variant));
    }
}
