//! Infer full-position stop decisions from teacher returns and replay
//! equivalence independently of the search and its training data.
use super::{copy_package, kamotsu, learn, repo, report, success, Dir, Run};
use serde_json::json;
use std::{
    fs,
    path::{Path, PathBuf},
};

pub(super) fn fixture(tmp: &Dir, name: &str) -> PathBuf {
    let pkg = tmp.path().join("source");
    fs::create_dir(&pkg).unwrap();
    let src = repo().join(format!("examples/learn-{name}"));
    copy_package(&src, &pkg);
    for file in ["inputs.json", "domain.json", "failures.json"] {
        if src.join(file).exists() {
            fs::copy(src.join(file), pkg.join(file)).unwrap();
        }
    }
    pkg
}

pub(super) fn compare(pkg: &Path, item: &str, target: &str, scope: &str, out: &Path) -> Run {
    learn(
        pkg,
        &[
            "--compare",
            "--item",
            item,
            "--as",
            target,
            "--prove-equivalent",
            scope,
        ],
        out,
    )
}

#[test]
fn graph_and_tree_infer_different_deadlines_past_255() {
    for (name, item, target, arch, width, rows, cases) in [
        (
            "graph",
            "flow::incoming",
            "flow::amounts",
            "gnn",
            "1",
            2404,
            204,
        ),
        ("tree", "tree::labels", "tree::both", "fold", "2", 5124, 144),
    ] {
        let tmp = Dir::new(name);
        let pkg = fixture(&tmp, &format!("function-{name}"));
        for scope in ["all", "domain.json", "failures.json"] {
            let out = tmp.path().join(scope);
            let mut opts = vec![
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
                "function",
                "--selection",
                "native",
                "--max-error",
                "0",
                "--prove-equivalent",
                scope,
            ];
            if name == "graph" {
                opts.extend(["--hops", "1"]);
            }
            success(learn(&pkg, &opts, &out));
            let info = report(&out, item, target);
            let accepted = super::shapes::check_native(&info);
            let guard = &info["model"]["function"];
            assert_eq!(guard["before_emit"], true);
            assert_eq!(guard["index"], "usize");
            assert_eq!(guard["limit"], "steps");
            assert_eq!(guard["tree"]["no"]["test"]["offset"], 257);
            if name == "tree" {
                assert_eq!(guard["tree"]["no"]["no"]["test"]["offset"], 300);
            }
            assert_eq!(info["validation"]["output_rows"], rows);
            let proof = &info["equivalence"];
            if scope == "all" {
                assert_eq!(proof["method"], "core-identity-v1");
                assert_eq!(accepted, 1);
            } else if scope == "failures.json" {
                assert_eq!(proof["method"], "exhaustive-allocations-v1");
                assert_eq!(proof["paths"], if name == "graph" { 56 } else { 132 });
                assert_eq!(accepted, 1);
                let rejected = &info["attempts"][0];
                assert_eq!(rejected["accepted"], false);
                assert!(rejected.get("native").is_none());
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
fn replay_nested_fusion_with_a_redundant_reservation() {
    let tmp = Dir::new("nested");
    let pkg = fixture(&tmp, "nested-fusion");
    let file = pkg.join("src/pairs.mkt");
    let push = "vec_push(&mut out, a);";
    let src = fs::read_to_string(&file).unwrap().replacen(
        push,
        &format!("let extra = vec_try_reserve(&mut out,1); if !extra {{return vec_new();}} {push}"),
        1,
    );
    fs::write(&file, &src).unwrap();
    let out = tmp.path().join("checked");
    success(compare(&pkg, "pairs::split", "pairs::joined", "all", &out));
    assert_eq!(fs::read_to_string(out.join("src/pairs.mkt")).unwrap(), src);
    let mut info = report(&out, "pairs::split", "pairs::joined");
    assert_eq!(info["selection"], "comparison");
    let proof = &mut info["equivalence"];
    assert_eq!(proof["method"], "core-nested-fusion-v1");
    assert_eq!(proof["teacher_fusions"][0]["depth"], 2);
    assert_eq!(proof["teacher_elided_reservations"], 2);
    assert_eq!(proof["candidate_elided_reservations"], 1);
    assert_eq!(proof["allocation"], "all");
    success(kamotsu(&out, &["learn", "--check-equivalence"]));
    proof["teacher_elided_reservations"] = json!(1);
    fs::write(out.join("learn.json"), serde_json::to_vec(&info).unwrap()).unwrap();
    let run = kamotsu(&out, &["learn", "--check-equivalence"]);
    assert_ne!(run.code, 0);
    assert!(run.summary().contains("differs from recomputation"));
}

#[test]
fn repeated_failure_is_distinct_from_an_empty_success() {
    let tmp = Dir::new("retry");
    let pkg = fixture(&tmp, "allocations");
    let check = |scope: &str, out: &Path| compare(&pkg, "retry::bulk", "retry::small", scope, out);
    let out = tmp.path().join("checked");
    success(check("domain.json", &out));
    let mut info = report(&out, "retry::bulk", "retry::small");
    let proof = &mut info["equivalence"];
    assert_eq!(proof["method"], "exhaustive-allocations-v1");
    assert_eq!(proof["inputs"], 88);
    assert_eq!(proof["paths"], 264);
    assert_eq!(proof["multiple_failure_paths"], 88);
    assert_eq!(proof["allocation_errors"], 88);
    assert_eq!(proof["max_queries"], 2);
    assert_eq!(proof["output_rows"], 176);
    success(kamotsu(&out, &["learn", "--check-equivalence"]));
    proof["paths"] = json!(176);
    fs::write(out.join("learn.json"), serde_json::to_vec(&info).unwrap()).unwrap();
    assert_ne!(kamotsu(&out, &["learn", "--check-equivalence"]).code, 0);
    let file = pkg.join("src/retry.mkt");
    let src = fs::read_to_string(&file).unwrap();
    let (prefix, body) = src.split_once("pub fn small").unwrap();
    let body = body.replace("return Err(AllocError);", "return Ok(vec_new());");
    fs::write(&file, format!("{prefix}pub fn small{body}")).unwrap();
    let mut domain: serde_json::Value =
        serde_json::from_slice(&fs::read(pkg.join("domain.json")).unwrap()).unwrap();
    domain.as_object_mut().unwrap().remove("allocation");
    fs::write(pkg.join("ordinary.json"), domain.to_string()).unwrap();
    success(check("ordinary.json", &tmp.path().join("ordinary")));
    let bad = tmp.path().join("bad");
    let run = check("domain.json", &bad);
    assert_ne!(run.code, 0);
    assert!(
        run.summary().contains("failures [0, 1]"),
        "{} / {}",
        run.summary(),
        run.stderr
    );
    assert!(!bad.exists());
}
