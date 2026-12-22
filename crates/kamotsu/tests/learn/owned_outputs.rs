//! Check the actual generated programs on inputs absent from training.
use super::shapes::{array, check_native};
use super::{learn, repo, report, same_file, success, Dir};
use makoto_core::{
    FnId,
    IntTy::{U32, U8},
    QName, Ty,
};
use makoto_interp::{Interpreter, Outcome, TreeInput, Value};
use serde_json::Value as Json;
use std::fs;

fn predict(
    pkg: &std::path::Path,
    module: &str,
    target: &str,
    arguments: impl FnOnce(&Ty) -> Vec<TreeInput>,
) -> Value {
    let library = kamotsu::load(pkg).unwrap();
    let p = library.program();
    let id = FnId(
        p.fns
            .iter()
            .position(|f| f.name == QName::new(module, target))
            .unwrap() as u32,
    );
    let args = arguments(&p.func(id).locals[0].ty);
    // Tree roots are borrowed. Keep their iterative drop owners alive.
    let interpreter = Interpreter::new(p).unwrap();
    let run = if args.len() == 1 {
        interpreter.run_function(
            id,
            std::slice::from_ref(args[0].value()),
            &[],
            &mut std::io::sink(),
        )
    } else {
        let columns = args.iter().map(|v| v.value().clone()).collect::<Vec<_>>();
        interpreter.run_function(id, &columns, &[], &mut std::io::sink())
    }
    .unwrap();
    assert!(run.contracts_ok() && run.unknown.is_empty());
    let Outcome::Returned(value) = run.outcome else {
        panic!("generated inference failed")
    };
    value
}

fn checked(info: &Json, channels: usize, n: usize) {
    assert!(check_native(info) > 0);
    assert_eq!(info["model"]["output_channels"], channels);
    assert_eq!(info["validation"]["coordinates"], n * channels);
    assert_eq!(info["validation"]["exact_coordinates"], n * channels);
    assert_eq!(info["validation"]["inputs"], info["validation"]["exact"]);
    assert_eq!(info["proof"]["assumptions"], 0);
}

#[test]
fn owned_graph_rows_have_no_padding_and_follow_vertex_indices() {
    let tmp = Dir::new("owned-vertices");
    let pkg = repo().join("examples/learn-variable-graph");
    for (item, target, width) in [("nodes", "all", 2), ("incoming", "amounts", 1)] {
        let input = repo().join("examples/learn-outputs/nodes.json");
        let out = tmp.path().join(target);
        let item = format!("flow::{item}");
        let name = format!("flow::{target}");
        let mut args = vec![
            "--item",
            &item,
            "--as",
            &name,
            "--architecture",
            "gnn",
            "--selection",
            "native",
            "--max-error",
            "0",
        ];
        if width == 2 {
            args.extend(["--hops", "2", "--inputs", input.to_str().unwrap()]);
        } else {
            args.extend(["--hops", "1", "--samples", "32"]);
        }
        success(learn(&pkg, &args, &out));
        let f = report(&out, &item, &name);
        assert_eq!(check_native(&f), 2);
        assert_eq!(f["model"]["variable_length"], true);
        assert_eq!(f["model"]["output_scope"], "nodes");
        assert_eq!(f["attempts"][0]["optimization"], "compact-node-buffers");
        assert_eq!(
            f["validation"]["coordinates"],
            f["validation"]["exact_coordinates"]
        );
        assert_eq!(f["proof"]["assumptions"], 0);
        same_file(&pkg, &out, "src/flow.spec.mkt");
        for len in [1, 4, 64, 65, 4096] {
            let mut a = vec![0; len];
            a[0] = 242;
            let dst = if len == 1 { 0 } else { 1 };
            let value = predict(&out, "flow", target, |_| {
                let mut args = vec![array(&a, U8)];
                if width == 2 {
                    args.push(array(&vec![3; len], U8));
                }
                args.extend([array(&[0, 0], U32), array(&[dst, dst], U32)]);
                if width == 2 {
                    args.extend([array(&[3, 8], U8), array(&[4, 2], U8)]);
                }
                args.into_iter().map(TreeInput::new).collect()
            });
            let Value::Vec(rows, _) = value else {
                panic!("vector")
            };
            assert_eq!(rows.len(), len);
            for (i, row) in rows.into_iter().enumerate() {
                let expected = match (width, i == dst as usize, len) {
                    (1, true, _) => Value::int(255, U8),
                    (1, false, _) => Value::int(0, U8),
                    (2, true, 1) => array(&[255, 30], U8),
                    (2, true, _) => array(&[11, 6], U8),
                    _ => array(&[0, 0], U8),
                };
                assert_eq!(row, expected);
            }
        }
    }
}

#[test]
fn learned_tree_streams_are_postorder_and_stack_safe() {
    let tmp = Dir::new("owned-trees");
    let pkg = repo().join("examples/learn-tree-outputs");
    let input = repo().join("examples/learn-hidden-fold/trees.json");
    for (teacher, target, width) in [
        ("totals", "root", 2),
        ("scores", "each", 1),
        ("labels", "both", 2),
    ] {
        let out = tmp.path().join(target);
        let item = format!("tree::{teacher}");
        let name = format!("tree::{target}");
        success(learn(
            &pkg,
            &[
                "--item",
                &item,
                "--as",
                &name,
                "--architecture",
                "fold",
                "--selection",
                "native",
                "--hidden-width",
                "2",
                "--inputs",
                input.to_str().unwrap(),
                "--max-error",
                "0",
            ],
            &out,
        ));
        let f = report(&out, &item, &name);
        checked(&f, width, if target == "root" { 40 } else { 146 });
        if target != "root" {
            assert_eq!(check_native(&f), 2);
            assert_eq!(f["attempts"][0]["optimization"], "reserve-tree-output");
        }
        assert_eq!(f["model"]["training_nodes"], 146);
        assert_eq!(f["model"]["subtree_max_error"], 0);
        assert_eq!(f["model"]["variable_length"], target != "root");
        same_file(&pkg, &out, "src/tree.spec.mkt");
        for depth in [1, 8193] {
            let value = predict(&out, "tree", target, |ty| {
                let Ty::Struct(id) = ty else { panic!("tree") };
                let node = |a, b, l, r| {
                    Value::Struct(
                        *id,
                        vec![
                            Value::int(a, U8),
                            Value::int(b, U8),
                            Value::Option(l),
                            Value::Option(r),
                        ],
                    )
                };
                let child = |n| Some(Box::new(Value::Box(Box::new(n))));
                let mut tree = node(230, 210, None, None);
                for k in 1..depth {
                    tree = if k % 2 == 0 {
                        node(0, 0, child(tree), None)
                    } else {
                        node(0, 0, None, child(tree))
                    };
                }
                vec![TreeInput::new(node(
                    30,
                    5,
                    child(tree),
                    child(node(8, 3, None, None)),
                ))]
            });
            if target == "root" {
                assert_eq!(value, array(&[255, 218], U8));
                continue;
            }
            assert_eq!(f["model"]["output_order"], "postorder");
            let Value::Vec(rows, _) = value else {
                panic!("vector")
            };
            assert_eq!(rows.len(), depth + 2);
            for (i, row) in rows.into_iter().enumerate() {
                let (a, b) = if i < depth {
                    (230, 210)
                } else if i == depth {
                    (8, 3)
                } else {
                    (255, 218)
                };
                let expected = if width == 1 {
                    Value::int(a - b, U8)
                } else {
                    array(&[a, b], U8)
                };
                assert_eq!(row, expected);
            }
        }
    }
}

#[test]
fn mismatched_teacher_length_never_publishes() {
    let tmp = Dir::new("bad-output-length");
    let pkg = tmp.path().join("bad");
    fs::create_dir(&pkg).unwrap();
    super::copy_package(&repo().join("examples/learn-variable-graph"), &pkg);
    let code = pkg.join("src/flow.mkt");
    let body = fs::read_to_string(&code).unwrap();
    let pos = body.find("pub fn incoming(").unwrap();
    let insert = pos + body[pos..].find('{').unwrap() + 1;
    let mut bad = body;
    bad.insert_str(insert, "\n    if x.len() == 1 { return vec_new(); }");
    fs::write(code, bad).unwrap();
    let out = tmp.path().join("refused");
    let result = learn(
        &pkg,
        &[
            "--item",
            "flow::incoming",
            "--as",
            "flow::amounts",
            "--architecture",
            "gnn",
            "--samples",
            "8",
            "--max-error",
            "0",
        ],
        &out,
    );
    assert!(result.has_error("K0603"), "{}", result.summary());
    assert!(
        result.summary().contains("expected 1 node outputs"),
        "{}",
        result.summary()
    );
    assert!(!out.exists());
}

#[test]
fn fallible_graph_inference_returns_an_error_on_allocation_failure() {
    let tmp = Dir::new("fallible-graph");
    let pkg = tmp.path().join("package");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::copy(
        repo().join("examples/learn-variable-graph/Kamotsu.toml"),
        pkg.join("Kamotsu.toml"),
    )
    .unwrap();
    fs::write(
        pkg.join("src/flow.spec.mkt"),
        r#"
pub fn exact(x: &[u8], src: &[u32], dst: &[u32]) -> Result<Vec<u8>, AllocError>
    uses alloc
    ensures x.len() == 0 ==> is_ok(result);
pub fn preview(x: &[u8], src: &[u32], dst: &[u32]) -> Result<Vec<u8>, AllocError>
    uses alloc
    ensures x.len() == 0 ==> is_ok(result);
example exact([], [], []) admits Ok([]);
example preview([], [], []) admits Ok([]);
example exact([], [], []) forbids Err(AllocError);
example preview([], [], []) forbids Err(AllocError);
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("src/flow.mkt"),
        r#"
pub fn exact(x: &[u8], src: &[u32], dst: &[u32]) -> Result<Vec<u8>, AllocError> {
    let mut out: Vec<u8> = vec_new();
    if x.len() == 0 { return Ok(out); }
    let ready = vec_try_reserve(&mut out, x.len());
    if !ready { return Err(AllocError); }
    vec_extend_from_slice(&mut out, &x);
    Ok(out)
}
pub fn preview(x: &[u8], src: &[u32], dst: &[u32]) -> Result<Vec<u8>, AllocError> {
    exact(&x, &src, &dst)
}
"#,
    )
    .unwrap();
    let out = tmp.path().join("out");
    success(learn(
        &pkg,
        &[
            "--item",
            "flow::exact",
            "--as",
            "flow::preview",
            "--architecture",
            "gnn",
            "--hops",
            "1",
            "--samples",
            "20",
            "--selection",
            "native",
            "--max-error",
            "0",
        ],
        &out,
    ));
    let info = report(&out, "flow::exact", "flow::preview");
    assert_eq!(check_native(&info), 2);
    let library = kamotsu::load(&out).unwrap();
    let p = library.program();
    let id = FnId(
        p.fns
            .iter()
            .position(|f| f.name == QName::new("flow", "preview"))
            .unwrap() as u32,
    );
    let args = [array(&[4, 7], U8), array(&[], U32), array(&[], U32)];
    let run = Interpreter::new(p)
        .unwrap()
        .with_alloc_failure(makoto_interp::AllocFailure::At(0))
        .run_function(id, &args, &[], &mut std::io::sink())
        .unwrap();
    assert!(run.contracts_ok() && run.unknown.is_empty());
    assert_eq!(run.allocations, 1);
    assert!(matches!(
        run.outcome,
        Outcome::Returned(Value::Variant(_, 1, _))
    ));
}

#[test]
fn tree_record_outputs_preserve_named_fields_at_width_four() {
    let tmp = Dir::new("record-tree");
    let pkg = tmp.path().join("package");
    fs::create_dir(&pkg).unwrap();
    super::copy_package(&repo().join("examples/learn-tree-outputs"), &pkg);
    let spec = pkg.join("src/tree.spec.mkt");
    let src = fs::read_to_string(&spec).unwrap();
    let (tree, _) = src.split_once("pub fn totals").unwrap();
    fs::write(spec, format!("{tree}{}", r#"
#[derive(Copy)]
pub struct Totals {
    pub have: u8,
    pub want: u8,
}
pub fn totals(n: &Tree) -> Totals
    ensures n.demand == 255 ==> result.want == 255;
pub fn root(n: &Tree) -> Totals
    ensures n.demand == 255 ==> result.want == 255;
example totals(Tree { supply: 7, demand: 255, left: None, right: None }) admits Totals { have: 7, want: 255 };
example totals(Tree { supply: 7, demand: 255, left: None, right: None }) forbids Totals { have: 7, want: 1 };
example root(Tree { supply: 7, demand: 255, left: None, right: None }) admits Totals { have: 7, want: 255 };
example root(Tree { supply: 7, demand: 255, left: None, right: None }) forbids Totals { have: 7, want: 1 };
"#)).unwrap();
    let body = pkg.join("src/tree.mkt");
    let src = fs::read_to_string(&body).unwrap();
    let (helpers, _) = src.split_once("pub fn totals").unwrap();
    fs::write(
        body,
        format!(
            "{helpers}{}",
            r#"
pub fn totals(n: &Tree) -> Totals {
    Totals { have: supply(&n, u64::MAX), want: demand(&n, u64::MAX) }
}
pub fn root(n: &Tree) -> Totals { totals(&n) }
"#
        ),
    )
    .unwrap();
    let out = tmp.path().join("out");
    let input = repo().join("examples/learn-hidden-fold/trees.json");
    success(learn(
        &pkg,
        &[
            "--item",
            "tree::totals",
            "--as",
            "tree::root",
            "--architecture",
            "fold",
            "--hidden-width",
            "4",
            "--inputs",
            input.to_str().unwrap(),
            "--selection",
            "native",
            "--max-error",
            "0",
        ],
        &out,
    ));
    let f = report(&out, "tree::totals", "tree::root");
    checked(&f, 2, 40);
    assert_eq!(f["model"]["hidden_width"], 4);
    assert_eq!(
        f["model"]["output_fields"],
        serde_json::json!(["have", "want"])
    );
}
