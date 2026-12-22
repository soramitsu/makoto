//! Caller-provided guards are evaluated during training and compiled into
//! the learned package. Only the stop test is supplied.
use super::{copy_package, edit, kamotsu, learn, repo, report, success, Dir, Run};
use std::{
    fs,
    path::{Path, PathBuf},
};

const GRAPH: &[&str] = &[
    "--item",
    "flow::incoming",
    "--as",
    "flow::amounts",
    "--architecture",
    "gnn",
    "--hops",
    "1",
    "--max-error",
    "0",
    "--inputs",
    "inputs.json",
];

fn source(tmp: &Dir, name: &str) -> PathBuf {
    let src = repo().join(format!("examples/learn-{name}"));
    let pkg = tmp.path().join("teacher");
    fs::create_dir(&pkg).unwrap();
    copy_package(&src, &pkg);
    fs::copy(src.join("inputs.json"), pkg.join("inputs.json")).unwrap();
    pkg
}

fn checked(path: &Path, from: &str, to: &str, name: &str, width: u64, rows: u64, method: &str) {
    let info = report(path, from, to);
    assert!(super::shapes::check_native(&info) >= 1);
    assert_eq!(info["model"]["hidden_width"], width);
    assert_eq!(info["model"]["output_length"], "predicate");
    let guard = &info["model"]["predicate"];
    assert_eq!(guard["function"], name);
    assert_eq!(guard["index"], "usize");
    assert_eq!(guard["limit"], "steps");
    assert_eq!(guard["before_emit"], true);
    assert!(guard.get("tree").is_none());
    assert_eq!(info["validation"]["output_rows"], rows);
    assert_eq!(info["equivalence"]["method"], method);
    success(kamotsu(path, &["learn", "--check-equivalence"]));
}

#[test]
fn predicate_takes_the_full_position_and_fixes_the_context_width() {
    let tmp = Dir::new("custom-stop");
    let pkg = repo().join("examples/learn-custom-stop");
    let out = tmp.path().join("learned");
    let args = [
        GRAPH,
        &[
            "--stop-predicate",
            "flow::halt",
            "--selection",
            "native",
            "--prove-equivalent",
            "all",
        ],
    ]
    .concat();
    success(learn(&pkg, &args, &out));
    checked(
        &out,
        "flow::incoming",
        "flow::amounts",
        "flow::halt",
        1,
        2404,
        "core-identity-v1",
    );
    // Reuse a single interpreter thread for dependent evaluations.
    let lib = kamotsu::load(&out).unwrap();
    let p = lib.program();
    let id = makoto_core::FnId(p.fns.iter().position(|f| f.name.name == "halt").unwrap() as u32);
    use makoto_core::IntTy::{Usize, U8};
    use makoto_interp::{Interpreter, Outcome, Value};
    Interpreter::new(p)
        .unwrap()
        .with_function_runner(id, |run| {
            assert!(run(&[]).is_err());
            for (k, b) in [
                (0, false),
                (256, false),
                (257, false),
                (258, true),
                (514, true),
            ] {
                let args = [Value::int(1, U8), Value::int(1, U8), Value::int(k, Usize)];
                assert!(
                    matches!(run(&args).unwrap().outcome,Outcome::Returned(Value::Bool(x)) if x==b)
                );
            }
        })
        .unwrap();
}

#[test]
fn tree_calls_guard_with_every_row_and_context_channel() {
    let tmp = Dir::new("custom-tree");
    let pkg = source(&tmp, "predicate-tree");
    let file = pkg.join("src/tree.mkt");
    edit(
        &file,
        "pub fn labels",
        "fn finished(a:u8,b:u8,x:u8,y:u8,k:usize)->bool {
        if 9u8 <= b { true } else { a <= 2u8 }
    }
    pub fn labels",
    );
    edit(
        &file,
        "let halt = if 9u8 <= b { true } else { a <= 2u8 };",
        "let haltflag = finished(a, b, have, want, k);",
    );
    edit(&file, "if halt {", "if haltflag {");
    let out = tmp.path().join("learned");
    success(learn(
        &pkg,
        &[
            "--item",
            "tree::labels",
            "--as",
            "tree::both",
            "--architecture",
            "fold",
            "--inputs",
            "inputs.json",
            "--max-error",
            "0",
            "--selection",
            "native",
            "--output-length",
            "predicate",
            "--stop-predicate",
            "tree::finished",
            "--prove-equivalent",
            "all-success",
        ],
        &out,
    ));
    checked(
        &out,
        "tree::labels",
        "tree::both",
        "tree::finished",
        2,
        58,
        "core-reserve-v1",
    );
}

#[test]
fn refuse_bad_signature_effects_and_wrong_stopping_decisions_before_publication() {
    let tmp = Dir::new("bad-guard");
    let pkg = source(&tmp, "custom-stop");
    edit(
        &pkg.join("src/flow.mkt"),
        "pub fn incoming",
        "fn early(a:u8,context:u8,k:usize)->bool { true }
         fn bad(a:u8,context:u8,k:u8)->bool { false }
         fn effectful(a:u8,context:u8,k:usize)->bool uses alloc {
             let mut scratch: Vec<u8> = vec_new();
             vec_try_reserve(&mut scratch,1)
         }
         pub fn incoming",
    );
    let out = tmp.path().join("bad");
    let reject = |run: Run, why: &str| {
        assert_ne!(run.code, 0);
        assert!(
            run.summary().contains(why),
            "{} / {}",
            run.summary(),
            run.stderr
        );
        assert!(!out.exists());
    };
    for (name, why) in [
        ("flow::missing", "unknown stop predicate"),
        ("wrong::halt", "target module"),
        ("flow::bad", "usize position"),
        ("flow::effectful", "pure total function"),
        ("flow::early", "no graph model fits"),
    ] {
        let args = [GRAPH, &["--stop-predicate", name]].concat();
        reject(learn(&pkg, &args, &out), why);
    }
    let args = [
        GRAPH,
        &["--stop-predicate", "flow::halt", "--hidden-width", "2"],
    ]
    .concat();
    reject(learn(&pkg, &args, &out), "requires --hidden-width 1");
}
