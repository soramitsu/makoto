//! The only training information is the input file and the teacher.
//! Keep the published-package replay separate from selection and timing.
use super::shapes::check_native;
use super::{copy_package, edit, kamotsu, learn, repo, report, success, Dir, Run};
use serde_json::json;
use std::{fs, path::Path};

fn fit(pkg: &Path, kind: &str, scope: &str, out: &Path) -> Run {
    let (item, target, width) = match kind {
        "graph" => ("flow::incoming", "flow::amounts", "1"),
        "switch" => ("handoff::play", "handoff::preview", "1"),
        "tree" => ("tree::labels", "tree::both", "2"),
        _ => unreachable!(),
    };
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
        "sequence",
        "--inputs",
        "inputs.json",
        "--prove-equivalent",
        scope,
    ];
    if kind == "tree" {
        args.extend(["--architecture", "fold"]);
    } else {
        args.extend(["--architecture", "gnn", "--hops", "1"]);
    }
    learn(pkg, &args, out)
}

fn replay(out: &Path) -> Run {
    kamotsu(out, &["learn", "--check-equivalence"])
}

#[test]
fn native_selection_measures_generated_rows_and_replays_complete_finite_proofs() {
    let tmp = Dir::new("decode");
    for (kind, item, target, train, rows, channels, empty, covered, emitted) in [
        (
            "graph",
            "flow::incoming",
            "flow::amounts",
            16,
            921,
            1,
            3,
            348,
            1764,
        ),
        (
            "tree",
            "tree::labels",
            "tree::both",
            16,
            759,
            2,
            1,
            356,
            2570,
        ),
        (
            "switch",
            "handoff::play",
            "handoff::preview",
            11,
            780,
            3,
            2,
            306,
            1692,
        ),
    ] {
        let pkg = repo().join(format!("examples/learn-sequence-{kind}"));
        let out = tmp.path().join(kind);
        success(fit(&pkg, kind, "domain.json", &out));
        let info = report(&out, item, target);
        assert_eq!(check_native(&info), 2, "{kind}");
        let model = &info["model"];
        assert_eq!(model["output_scope"], "sequence");
        assert_eq!(model["output_channels"], channels);
        assert_eq!(model["decoder"]["limit"], 255);
        assert_eq!(model["decoder"]["kind"], "autoregressive");
        let validation = &info["validation"];
        assert_eq!(validation["exact_lengths"], train);
        assert_eq!(validation["exact"], train);
        assert_eq!(validation["empty_outputs"], empty);
        assert_eq!(validation["output_rows"], rows);
        assert_eq!(validation["exact_coordinates"], rows * channels);
        let proof = &info["equivalence"];
        assert_eq!(proof["method"], "exhaustive-interpreter-v1");
        assert_eq!(proof["inputs"], covered);
        assert_eq!(proof["output_rows"], emitted);
        assert_eq!(proof["coordinates"], emitted * channels);
        if kind == "switch" {
            // Reads must see the preceding row even when another channel
            // is about to overwrite it. The final component needs time too.
            assert_eq!(model["edge_weights"], json!([[1]]));
            assert_eq!(
                model["decoder"]["transition"],
                json!([
                    {"weights":[0,0,1,0,0],"bias":0},
                    {"weights":[0,1,0,0,0],"bias":0},
                    {"weights":[0,1,0,0,1],"bias":0},
                ])
            );
        }
        let check = replay(&out);
        assert_eq!(&check.record("equivalence").unwrap()["equivalence"], proof);
        success(check);
    }
}

#[test]
fn all_inputs_recomputes_scalar_equivalence_inside_loops_and_recursion() {
    let tmp = Dir::new("symbolic");
    for (kind, item, target) in [
        ("graph", "flow::incoming", "flow::amounts"),
        ("tree", "tree::labels", "tree::both"),
    ] {
        let pkg = repo().join(format!("examples/learn-sequence-{kind}"));
        let out = tmp.path().join(kind);
        success(fit(&pkg, kind, "all", &out));
        let mut info = report(&out, item, target);
        assert_eq!(check_native(&info), 1);
        let proof = &info["equivalence"];
        assert_eq!(proof["domain"], "all");
        assert_eq!(proof["method"], "core-scalar-v1");
        assert_ne!(proof["teacher_digest"], proof["candidate_digest"]);
        assert!(proof["symbolic_regions"].as_u64().unwrap() >= 2);
        assert!(proof["decision_nodes"].as_u64().unwrap() > 0);
        success(replay(&out));
        info["equivalence"]["symbolic_regions"] = json!(0);
        fs::write(out.join("learn.json"), serde_json::to_vec(&info).unwrap()).unwrap();
        let check = replay(&out);
        assert_ne!(check.code, 0);
        assert!(
            check.summary().contains("proof differs from recomputation"),
            "{}",
            check.summary()
        );
    }
}

#[test]
fn unseen_threshold_error_blocks_publication_without_a_domain() {
    let tmp = Dir::new("changed-comparison");
    let src = repo().join("examples/learn-sequence-graph");
    let pkg = tmp.path().join("changed");
    fs::create_dir(&pkg).unwrap();
    copy_package(&src, &pkg);
    fs::copy(src.join("inputs.json"), pkg.join("inputs.json")).unwrap();
    // No training case hits the first differing subtotal, 254.
    edit(&pkg.join("src/flow.mkt"), "sum >= 256", "sum >= 254");
    let out = tmp.path().join("never");
    let run = fit(&pkg, "graph", "all", &out);
    assert_ne!(run.code, 0);
    assert!(
        run.summary().contains("executable Core differs"),
        "{}",
        run.summary()
    );
    assert!(!out.exists());
    fs::write(
        pkg.join("domain.json"),
        json!({"kind":"graph","max_nodes":1,"max_edges":1,"values":[254]}).to_string(),
    )
    .unwrap();
    let run = fit(&pkg, "graph", "domain.json", &out);
    assert_ne!(run.code, 0);
    assert!(
        run.summary().contains("equivalence counterexample"),
        "{}",
        run.summary()
    );
    assert!(!out.exists());
}

#[test]
fn fallible_decoder_uses_the_whole_graph_and_propagates_allocation_failure() {
    use super::shapes::array;
    use makoto_core::{
        FnId,
        IntTy::{U32, U8},
        QName,
    };
    use makoto_interp::{AllocFailure, Interpreter, Outcome, Value};

    let tmp = Dir::new("fallible-sequence");
    let pkg = tmp.path().join("input");
    fs::create_dir_all(pkg.join("src")).unwrap();
    let source = repo().join("examples/learn-sequence-graph");
    fs::copy(source.join("Kamotsu.toml"), pkg.join("Kamotsu.toml")).unwrap();
    fs::copy(source.join("inputs.json"), pkg.join("inputs.json")).unwrap();
    fs::copy(source.join("domain.json"), pkg.join("domain.json")).unwrap();
    fs::write(
        pkg.join("src/flow.spec.mkt"),
        r#"
pub fn incoming(x: &[u8], src: &[u32], dst: &[u32]) -> Result<Vec<u8>, AllocError>
    uses alloc
    ensures x.len() == 0 ==> is_ok(result);
pub fn amounts(x: &[u8], src: &[u32], dst: &[u32]) -> Result<Vec<u8>, AllocError>
    uses alloc
    ensures x.len() == 0 ==> is_ok(result);
example incoming([2, 1], [], []) admits Ok([3, 2, 1]);
example amounts([2, 1], [], []) admits Ok([3, 2, 1]);
example incoming([], [], []) forbids Err(AllocError);
example amounts([], [], []) forbids Err(AllocError);
"#,
    )
    .unwrap();
    // Unlike a sum over senders, isolated vertices affect this length.
    fs::write(
        pkg.join("src/flow.mkt"),
        r#"
pub fn incoming(x: &[u8], src: &[u32], dst: &[u32]) -> Result<Vec<u8>, AllocError> {
    let mut out: Vec<u8> = vec_new();
    if x.len() == 0 { return Ok(out); }
    let mut n = 0u8;
    let mut i: usize = 0;
    while i < x.len()
        invariant i <= x.len()
        decreases x.len() - i
    {
        let total = (x[i] as u16) + (n as u16);
        n = if total > 255 { 255u8 } else { total as u8 };
        i = i + 1;
    }
    while n > 0
        decreases n
    {
        let ok = vec_try_reserve(&mut out, 1);
        if !ok { return Err(AllocError); }
        vec_push(&mut out, n);
        n = n - 1;
    }
    Ok(out)
}
pub fn amounts(x: &[u8], src: &[u32], dst: &[u32]) -> Result<Vec<u8>, AllocError> {
    incoming(&x,&src,&dst)
}
"#,
    )
    .unwrap();
    let out = tmp.path().join("output");
    success(fit(&pkg, "graph", "domain.json", &out));
    let info = report(&out, "flow::incoming", "flow::amounts");
    assert_eq!(check_native(&info), 2);
    assert_eq!(info["model"]["layers"][0]["own"], json!([[1]]));
    assert_eq!(info["model"]["layers"][0]["incoming"], json!([[0]]));
    success(replay(&out));
    let lib = kamotsu::load(&out).unwrap();
    let p = lib.program();
    let id = FnId(
        p.fns
            .iter()
            .position(|f| f.name == QName::new("flow", "amounts"))
            .unwrap() as u32,
    );
    let args = [array(&[4, 7], U8), array(&[], U32), array(&[], U32)];
    let run = Interpreter::new(p)
        .unwrap()
        .with_alloc_failure(AllocFailure::At(0))
        .run_function(id, &args, &[], &mut std::io::sink())
        .unwrap();
    assert!(run.contracts_ok() && run.unknown.is_empty());
    assert_eq!(run.allocations, 1);
    assert!(matches!(
        run.outcome,
        Outcome::Returned(Value::Variant(_, 1, _))
    ));
}
