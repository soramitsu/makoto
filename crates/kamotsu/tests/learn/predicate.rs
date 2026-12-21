//! A change in allocation order can preserve every successful output
//! without preserving the result under an injected allocation failure.
use super::shapes::{array, check_native};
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
        "predicate",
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
    let pkg = repo().join(format!("examples/learn-predicate-{kind}"));
    success(fit(&pkg, kind, scope, out));
    let (item, target, _) = names(kind);
    let module = item.split_once("::").unwrap().0;
    same_file(&pkg, out, "Kamotsu.toml");
    same_file(&pkg, out, &format!("src/{module}.spec.mkt"));
    let info = report(out, item, target);
    assert_eq!(info["proof"]["assumptions"], 0);
    let model = &info["model"];
    assert_eq!(model["output_length"], "predicate");
    assert_eq!(model["output_scope"], "sequence");
    assert!(model.get("count").is_none());
    assert!(model.get("stop").is_none());
    let predicate = &model["predicate"];
    assert_eq!(predicate["before_emit"], true);
    assert_eq!(predicate["limit"], "steps");
    let root = &predicate["tree"];
    assert!(root["test"].is_object());
    assert!(root["yes"].is_object() || root["no"].is_object());
    let (inputs, rows, empty, channels) = if kind == "graph" {
        (24, 862, 3, 1)
    } else {
        (26, 58, 10, 2)
    };
    assert_eq!(model["output_channels"], channels);
    let validation = &info["validation"];
    assert_eq!(validation["exact"], inputs);
    assert_eq!(validation["exact_lengths"], inputs);
    assert_eq!(validation["empty_outputs"], empty);
    assert_eq!(validation["output_rows"], rows);
    assert_eq!(validation["exact_coordinates"], rows * channels);
    let replay = kamotsu(out, REPLAY);
    assert_eq!(
        replay.record("equivalence").unwrap()["equivalence"],
        info["equivalence"]
    );
    success(replay);
    info
}

fn refused(run: Run, reason: &str) {
    assert_ne!(run.code, 0);
    assert!(run.summary().contains(reason), "{}", run.summary());
}

#[test]
fn predicate_native_selection_checks_every_held_out_length_and_byte() {
    let tmp = Dir::new("predicate-domain");
    for (kind, cases, rows, width) in [("graph", 1620, 4043, 1), ("tree", 1584, 777, 2)] {
        let out = tmp.path().join(kind);
        let info = checked(kind, "domain.json", &out);
        assert_eq!(check_native(&info), 2);
        let proof = &info["equivalence"];
        assert_eq!(proof["method"], "exhaustive-interpreter-v1");
        assert_eq!(proof["domain"]["steps"], json!([0, 2, 17]));
        assert_eq!(proof["inputs"], cases);
        assert_eq!(proof["output_rows"], rows);
        assert_eq!(proof["coordinates"], rows * width);
    }
}

fn check_allocation_boundary(out: &Path) {
    use makoto_core::{
        FnId,
        IntTy::{Usize, U32, U8},
        QName,
    };
    use makoto_interp::{AllocFailure, Interpreter, Outcome, Value};

    let lib = kamotsu::load(out).unwrap();
    let p = lib.program();
    let args = [
        array(&[10], U8),
        array(&[0], U32),
        array(&[0], U32),
        Value::int(5, Usize),
    ];
    let execute = |name: &str, failure| {
        let id = FnId(
            p.fns
                .iter()
                .position(|f| f.name == QName::new("flow", name))
                .unwrap() as u32,
        );
        let run = Interpreter::new(p)
            .unwrap()
            .with_alloc_failure(failure)
            .run_function(id, &args, &[], &mut std::io::sink())
            .unwrap();
        assert!(run.contracts_ok() && run.unknown.is_empty());
        let Outcome::Returned(Value::Vec(rows, _)) = run.outcome else {
            panic!("expected a returned byte vector");
        };
        rows
    };
    let expected = [10, 9, 8].map(|x| Value::int(x, U8));
    for name in ["incoming", "amounts"] {
        assert_eq!(execute(name, AllocFailure::Never), expected);
    }
    // The teacher's up-front reserve fits all three rows. The learned
    // implementation grows again for its second row and can fail here.
    assert_eq!(execute("incoming", AllocFailure::At(1)), expected);
    assert!(execute("amounts", AllocFailure::At(1)).is_empty());
}

#[test]
fn success_proof_replays_and_cannot_be_promoted_to_strict_equivalence() {
    let tmp = Dir::new("predicate-reserve");
    for kind in ["graph", "tree"] {
        let out = tmp.path().join(kind);
        let mut info = checked(kind, "all-success", &out);
        assert_eq!(check_native(&info), 1);
        let proof = &info["equivalence"];
        assert_eq!(proof["domain"], "all-success");
        assert_eq!(proof["method"], "core-reserve-v1");
        assert_eq!(proof["allocation"], "successful");
        assert_eq!(proof["observations"], "return-values");
        assert_ne!(proof["teacher_digest"], proof["candidate_digest"]);
        assert_eq!(proof["teacher_reservations"], 2);
        assert_eq!(proof["candidate_reservations"], 1);
        if kind == "graph" {
            check_allocation_boundary(&out);
        }
        info["equivalence"]["allocation"] = json!("all");
        fs::write(out.join("learn.json"), serde_json::to_vec(&info).unwrap()).unwrap();
        refused(kamotsu(&out, REPLAY), "proof differs from recomputation");

        let src = repo().join(format!("examples/learn-predicate-{kind}"));
        let never = tmp.path().join("strict");
        refused(fit(&src, kind, "all", &never), "executable Core differs");
        assert!(!never.exists());
    }
}

#[test]
fn a_changed_guard_outside_training_blocks_success_and_finite_proofs() {
    let tmp = Dir::new("predicate-changed");
    let src = repo().join("examples/learn-predicate-graph");
    let pkg = tmp.path().join("changed");
    fs::create_dir(&pkg).unwrap();
    copy_package(&src, &pkg);
    fs::copy(src.join("inputs.json"), pkg.join("inputs.json")).unwrap();
    // With a zero starting signal the intended output has exactly 511
    // zeros. This fault makes the first decision terminal instead.
    edit(
        &pkg.join("src/flow.mkt"),
        "if halt {",
        "if halt || limit == 511 {",
    );
    fs::write(
        pkg.join("domain.json"),
        json!({"kind":"graph","max_nodes":1,"max_edges":0,"values":[0],"steps":[511]}).to_string(),
    )
    .unwrap();
    for (scope, reason) in [
        ("all-success", "executable Core differs"),
        ("domain.json", "equivalence counterexample"),
    ] {
        let out = tmp.path().join("never");
        refused(fit(&pkg, "graph", scope, &out), reason);
        assert!(!out.exists());
    }
}

#[test]
fn successful_reservations_still_have_to_cover_every_push() {
    let tmp = Dir::new("predicate-capacity");
    let src = repo().join("examples/learn-predicate-graph");
    let pkg = tmp.path().join("invalid");
    fs::create_dir(&pkg).unwrap();
    copy_package(&src, &pkg);
    fs::copy(src.join("inputs.json"), pkg.join("inputs.json")).unwrap();
    edit(
        &pkg.join("src/flow.mkt"),
        "vec_try_reserve(&mut out, 1)",
        "vec_try_reserve(&mut out, 0)",
    );
    let out = tmp.path().join("never");
    let run = fit(&pkg, "graph", "all-success", &out);
    assert!(
        run.errors().iter().any(|code| code == "K0201"),
        "{}",
        run.summary()
    );
    refused(run, "vec_push");
    assert!(!out.exists());
}

#[test]
fn a_nonmonotone_bit_test_survives_native_emission_and_replay() {
    let tmp = Dir::new("predicate-bit");
    let src = repo().join("examples/learn-predicate-graph");
    let pkg = tmp.path().join("bit");
    fs::create_dir(&pkg).unwrap();
    copy_package(&src, &pkg);
    for name in ["inputs.json", "domain.json"] {
        fs::copy(src.join(name), pkg.join(name)).unwrap();
    }
    edit(
        &pkg.join("src/flow.mkt"),
        "if a == 7u8 { true } else { a == 3u8 }",
        "(a & 4u8) != 0",
    );
    let spec = pkg.join("src/flow.spec.mkt");
    let cases = fs::read_to_string(&spec)
        .unwrap()
        .replace("admits [6, 5, 4]", "admits []")
        .replace("([3],", "([4],");
    fs::write(spec, cases).unwrap();
    let out = tmp.path().join("learned");
    success(fit(&pkg, "graph", "domain.json", &out));
    let info = report(&out, "flow::incoming", "flow::amounts");
    assert_eq!(check_native(&info), 2);
    let test = &info["model"]["predicate"]["tree"]["test"];
    assert_eq!(*test, json!({"op":"bit","bit":2,"left":{"channel":0}}));
    success(kamotsu(&out, REPLAY));
}
