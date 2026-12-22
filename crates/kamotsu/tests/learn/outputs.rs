//! Train from checked Makoto and exercise the published program via the
//! interpreter. The independent native drivers cover larger distributions.
use super::shapes::{array, check_native};
use super::{learn, repo, report, same_file, success, Dir};
use makoto_core::{
    FnId,
    IntTy::{U32, U8},
    QName, Ty,
};
use makoto_interp::{Interpreter, Outcome, TreeInput, Value};
use serde_json::json;
use std::fs;

#[test]
fn graph_output_shapes_preserve_order_padding_and_all_channels() {
    let temp = Dir::new("graph-outputs");
    let pkg = repo().join("examples/learn-outputs");
    for (item, target, width, channels, source) in [
        ("at", "preview", 2, 2, "../learn-hidden/graphs.json"),
        ("nodes", "all", 2, 2, "nodes.json"),
        ("incoming", "amounts", 1, 1, ""),
    ] {
        let item = format!("flow::{item}");
        let name = format!("flow::{target}");
        let out = temp.path().join(target);
        let input = pkg.join(source);
        let mut args = vec![
            "--item",
            &item,
            "--as",
            &name,
            "--architecture",
            "gnn",
            "--max-error",
            "0",
            "--selection",
            "native",
            "--hops",
            "2",
        ];
        if source.is_empty() {
            args.extend(["--samples", "24"]);
        } else {
            args.extend(["--inputs", input.to_str().unwrap()]);
        }
        success(learn(&pkg, &args, &out));
        let f = report(&out, &item, &name);
        assert_eq!(check_native(&f), 2);
        assert_eq!(f["model"]["hidden_width"], width);
        assert_eq!(f["model"]["output_channels"], channels);
        assert_eq!(f["validation"]["exact"], f["validation"]["inputs"]);
        assert_eq!(
            f["validation"]["coordinates"],
            f["validation"]["exact_coordinates"]
        );
        assert_eq!(f["proof"]["assumptions"], 0);
        same_file(&pkg, &out, "src/flow.spec.mkt");
        let library = kamotsu::load(&out).unwrap();
        let p = library.program();
        let id = FnId(
            p.fns
                .iter()
                .position(|f| f.name == QName::new("flow", target))
                .unwrap() as u32,
        );
        let interpreter = Interpreter::new(p).unwrap();
        let mut args = vec![
            array(&[245, 0, 0, 4], U8),
            array(&[203, 0, 0, 8], U8),
            array(&[0, 1], U32),
            array(&[1, 2], U32),
            array(&[14, 9], U8),
            array(&[2, 3], U8),
        ];
        let padded = |xs: &[i128]| {
            let mut result = [0; 64];
            result[..xs.len()].copy_from_slice(xs);
            array(&result, U8)
        };
        let expected = match target {
            "preview" => {
                args.push(Value::int(2, U32));
                array(&[255, 208], U8)
            }
            "all" => {
                assert_eq!(f["model"]["output_fields"], json!(["have", "want"]));
                assert_eq!(f["attempts"][0]["optimization"], "direct-output-scatter");
                let Ty::Struct(ty) = p.func(id).ret else {
                    panic!("record")
                };
                Value::Struct(ty, vec![padded(&[0, 14, 255]), padded(&[0, 2, 208])])
            }
            _ => {
                args.remove(1);
                args.truncate(3);
                padded(&[0, 245])
            }
        };
        let run = interpreter
            .run_function(id, &args, &[], &mut std::io::sink())
            .unwrap();
        assert!(run.contracts_ok());
        assert_eq!(run.outcome, Outcome::Returned(expected));
    }
}

#[test]
fn malformed_output_rows_never_publish() {
    let temp = Dir::new("graph-output-negative");
    let pkg = repo().join("examples/learn-outputs");
    let data = temp.path().join("invalid.json");
    let out = temp.path().join("unpublished");
    for row in [
        json!({"nodes":[1],"edges":[],"root":0}),
        json!({"nodes":vec![0;65],"edges":[]}),
        json!({"nodes":[4],"edges":[[0,1]]}),
    ] {
        fs::write(&data, serde_json::to_vec(&[&row, &row]).unwrap()).unwrap();
        let run = learn(
            &pkg,
            &[
                "--item",
                "flow::incoming",
                "--as",
                "flow::amounts",
                "--architecture",
                "gnn",
                "--inputs",
                data.to_str().unwrap(),
                "--max-error",
                "0",
            ],
            &out,
        );
        assert!(run.has_error("K0603"), "{}", run.summary());
        assert!(!out.exists());
    }
}

#[test]
fn vector_folds_have_room_for_sixteen_payloads_in_addition_to_links() {
    let temp = Dir::new("fold-wide");
    let original = repo().join("examples/learn-hidden-fold");
    let pkg = temp.path().join("wide");
    fs::create_dir(&pkg).unwrap();
    super::copy_package(&original, &pkg);
    let spec = pkg.join("src/tree.spec.mkt");
    let definitions = fs::read_to_string(&spec).unwrap();
    let mut fields = String::new();
    let mut values = String::new();
    for i in 2..16 {
        fields.push_str(&format!("pub extra{i}: u8,\n    "));
        values.push_str(&format!(r#""extra{i}":0,"#));
    }
    let (declarations, examples) = definitions.split_once("example score").unwrap();
    let declarations = declarations.replace("pub left:", &format!("{fields}pub left:"));
    let row = values.replace('"', "");
    let examples = examples.replace("Tree {", &format!("Tree {{ {row}"));
    fs::write(&spec, format!("{declarations}example score{examples}")).unwrap();
    let trees = fs::read_to_string(original.join("trees.json")).unwrap();
    let input = temp.path().join("wide.json");
    fs::write(&input, trees.replace('{', &format!("{{{values}"))).unwrap();
    let out = temp.path().join("learned");
    success(learn(
        &pkg,
        &[
            "--item",
            "tree::score",
            "--as",
            "tree::preview",
            "--architecture",
            "fold",
            "--inputs",
            input.to_str().unwrap(),
            "--max-error",
            "0",
            "--selection",
            "static",
        ],
        &out,
    ));
    let f = report(&out, "tree::score", "tree::preview");
    assert_eq!(f["model"]["hidden_width"], 2);
    assert_eq!(f["model"]["features"].as_array().unwrap().len(), 16);
    assert_eq!(f["model"]["subtree_max_error"], 0);
}

#[test]
fn folded_vectors_disambiguate_equal_subtrees_at_unseen_depth() {
    let temp = Dir::new("fold-vector");
    let pkg = repo().join("examples/learn-hidden-fold");
    let out = temp.path().join("learned");
    let input = pkg.join("trees.json");
    let args = &[
        "--item",
        "tree::score",
        "--as",
        "tree::preview",
        "--architecture",
        "fold",
        "--inputs",
        input.to_str().unwrap(),
        "--max-error",
        "0",
        "--selection",
        "native",
        "--hidden-width",
    ];
    let narrow = learn(&pkg, &[&args[..], &["1"]].concat(), &out);
    assert!(narrow.has_error("K0603"), "{}", narrow.summary());
    assert!(!out.exists());
    success(learn(&pkg, &[&args[..], &["auto"]].concat(), &out));
    let f = report(&out, "tree::score", "tree::preview");
    assert_eq!(check_native(&f), 3);
    assert_eq!(f["model"]["encoder"], "hidden-fold");
    assert_eq!(f["model"]["subtree_max_error"], 0);
    assert_eq!(f["validation"]["exact"], 40);
    same_file(&pkg, &out, "src/tree.spec.mkt");
    let library = kamotsu::load(&out).unwrap();
    let p = library.program();
    let id = FnId(
        p.fns
            .iter()
            .position(|f| f.name == QName::new("tree", "preview"))
            .unwrap() as u32,
    );
    let Ty::Struct(ty) = p.func(id).locals[0].ty else {
        panic!("tree")
    };
    let node = |a, b, l, r| {
        Value::Struct(
            ty,
            vec![
                Value::int(a, U8),
                Value::int(b, U8),
                Value::Option(l),
                Value::Option(r),
            ],
        )
    };
    let mut root = node(235, 115, None, None);
    for i in 1..16384 {
        let child = Some(Box::new(Value::Box(Box::new(root))));
        root = if i % 2 == 0 {
            node(0, 0, child, None)
        } else {
            node(0, 0, None, child)
        };
    }
    let tree = TreeInput::new(node(
        60,
        10,
        Some(Box::new(Value::Box(Box::new(root)))),
        None,
    ));
    let result = Interpreter::new(p)
        .unwrap()
        .run_function(
            id,
            std::slice::from_ref(tree.value()),
            &[],
            &mut std::io::sink(),
        )
        .unwrap();
    assert!(result.contracts_ok() && result.unknown.is_empty());
    assert_eq!(result.outcome, Outcome::Returned(Value::int(130, U8)));
}
