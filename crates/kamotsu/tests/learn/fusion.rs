//! Fusion must preserve both typed accumulators, checked accesses and
//! the observable reservation policy selected by the caller.
use super::{copy_package, edit, kamotsu, learn, repo, report, success, Dir, Run};
use serde_json::json;
use std::{fs, path::Path};

fn fit(pkg: &Path, scope: &str, out: &Path) -> Run {
    learn(
        pkg,
        &[
            "--item",
            "flow::incoming",
            "--as",
            "flow::amounts",
            "--architecture",
            "gnn",
            "--hidden-width",
            "2",
            "--hops",
            "1",
            "--inputs",
            "inputs.json",
            "--max-error",
            "0",
            "--selection",
            "native",
            "--output-length",
            "predicate",
            "--prove-equivalent",
            scope,
        ],
        out,
    )
}
fn reject(run: Run) {
    assert_ne!(run.code, 0);
    assert!(
        run.summary().contains("executable Core differs"),
        "{}",
        run.summary()
    );
}
#[test]
fn independent_pooling_loops_fuse_under_both_allocation_policies() {
    let tmp = Dir::new("fusion");
    let source = repo().join("examples/learn-fusion");
    let pkg = tmp.path().join("teacher");
    fs::create_dir(&pkg).unwrap();
    copy_package(&source, &pkg);
    fs::copy(source.join("inputs.json"), pkg.join("inputs.json")).unwrap();
    for scope in ["all", "all-success"] {
        if scope == "all-success" {
            edit(
                &pkg.join("src/flow.mkt"),
                "let mut out: Vec<[u8; 2]> = vec_new();",
                "let mut out: Vec<[u8; 2]> = vec_new();
                let initialized = vec_try_reserve(&mut out,8);
                if !initialized {return vec_new();}",
            );
            let never = tmp.path().join("never");
            reject(fit(&pkg, "all", &never));
            assert!(!never.exists());
        }
        let out = tmp.path().join(scope);
        success(fit(&pkg, scope, &out));
        let mut info = report(&out, "flow::incoming", "flow::amounts");
        assert_eq!(super::shapes::check_native(&info), 1);
        let proof = &info["equivalence"];
        assert_eq!(proof["method"], "core-fusion-v1");
        assert_eq!(proof["domain"], scope);
        assert_eq!(proof["candidate_fusions"], json!([]));
        assert_eq!(proof["teacher_fusions"][0]["loops"], 2);
        assert_eq!(proof["teacher_fusions"][0]["accumulators"], 2);
        assert_eq!(proof["teacher_fusions"][0]["bounds_checks"], 2);
        assert_eq!(proof["teacher_fusions"][0]["array_limit"], 4096);
        if scope == "all-success" {
            assert_eq!(proof["teacher_reservations"], 2);
            assert_eq!(proof["candidate_reservations"], 1);
        } else {
            assert_eq!(proof["teacher_reservations"], 0);
        }
        let replay = || kamotsu(&out, &["learn", "--check-equivalence"]);
        success(replay());
        info["equivalence"]["teacher_fusions"][0]["loops"] = json!(3);
        fs::write(out.join("learn.json"), serde_json::to_vec(&info).unwrap()).unwrap();
        let run = replay();
        assert_ne!(run.code, 0);
        assert!(run.summary().contains("differs from recomputation"));
    }
}
