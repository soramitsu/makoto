//! Infer counts from graph and tree inputs without a step argument.
use super::{copy_package, kamotsu, learn, repo, report, success, Dir};
use serde_json::json;
use std::{fs, path::Path};

const ROWS: &str = r#"
    let mut out: Vec<u8> = vec_new();
    let ready = vec_try_reserve(&mut out, count);
    if !ready { return vec_new(); }
    let mut k = 0usize;
    while k < count
        invariant k <= count
        invariant count <= capacity(out)
        decreases count - k
    {
        if out.len() >= count { return vec_new(); }
        vec_push(&mut out, k as% u8);
        k = k + 1;
    }
    if out.len() != count { return vec_new(); }
    out
"#;

fn graph_fixture(tmp: &Dir, count: &str, sample: &str) -> std::path::PathBuf {
    let pkg = tmp.path().join("teacher");
    fs::create_dir(&pkg).unwrap();
    copy_package(&repo().join("examples/learn-stream-graph"), &pkg);
    let args = "x:&[u8],src:&[u32],dst:&[u32]";
    let contract = "x.len() == 0 ==> result.len() == 0";
    let spec = format!(
        "pub fn exact({args}) -> Vec<u8> uses alloc ensures {contract};
        pub fn preview({args}) -> Vec<u8> uses alloc ensures {contract};
        example exact({sample}) admits [0,1,2];
        example exact([],[],[]) forbids [3];
        example preview({sample}) admits [0,1,2];
        example preview([],[],[]) forbids [3];"
    );
    let source = format!(
        "pub fn exact({args}) -> Vec<u8> {{ {count} {ROWS} }}
                        pub fn preview({args}) -> Vec<u8> {{ exact(&x,&src,&dst) }}"
    );
    fs::write(pkg.join("src/flow.mkt"), source).unwrap();
    fs::write(pkg.join("src/flow.spec.mkt"), spec).unwrap();
    pkg
}

fn check(
    pkg: &Path,
    out: &Path,
    tree: bool,
    inputs: serde_json::Value,
    domain: serde_json::Value,
    rule: serde_json::Value,
) {
    fs::write(pkg.join("inputs.json"), inputs.to_string()).unwrap();
    fs::write(pkg.join("domain.json"), domain.to_string()).unwrap();
    let (item, target, arch) = if tree {
        ("tree::exact", "tree::preview", "fold")
    } else {
        ("flow::exact", "flow::preview", "gnn")
    };
    let mut args = vec![
        "--item",
        item,
        "--as",
        target,
        "--architecture",
        arch,
        "--hidden-width",
        "1",
        "--output-length",
        "sequence",
        "--inputs",
        "inputs.json",
        "--max-error",
        "0",
        "--selection",
        "native",
        "--prove-equivalent",
        "domain.json",
    ];
    if !tree {
        args.extend(["--hops", "1"]);
    }
    success(learn(pkg, &args, out));
    let info = report(out, item, target);
    assert_eq!(super::shapes::check_native(&info), 2);
    assert!(info["attempts"]
        .as_array()
        .unwrap()
        .iter()
        .any(|a| a["optimization"] == "position-sequence"));
    let model = &info["model"];
    assert_eq!(model["output_length"], "stream");
    assert_eq!(model["count"], rule);
    assert_eq!(
        model["decoder"]["transition"],
        json!([{"weights":[0,0,1],"bias":0}])
    );
    assert_eq!(
        info["validation"]["exact"],
        inputs.as_array().unwrap().len()
    );
    assert_eq!(info["equivalence"]["domain"], domain);
    success(kamotsu(out, &["learn", "--check-equivalence"]));
    if tree {
        check_deep_count(out);
    }
    // A short training batch can favor either candidate. Also force the
    // ordinary recurrent loop and check that it skips unused encoding.
    let selected = args.iter().position(|&s| s == "native").unwrap();
    args[selected] = "static";
    let plain = out.with_file_name("static");
    success(learn(pkg, &args, &plain));
    for dir in [out, plain.as_path()] {
        let module = if tree { "tree" } else { "flow" };
        let body = fs::read_to_string(dir.join(format!("src/{module}.mkt"))).unwrap();
        assert!(!body.contains("learnfold") && !body.contains("learnpool"));
    }
}

#[test]
fn sequence_promotes_to_a_raw_feature_sum_and_keeps_position_past_255() {
    let tmp = Dir::new("graph-feature-count");
    let pkg = graph_fixture(
        &tmp,
        r#"
        if x.len()==0 {return vec_new();}
        let mut count=0usize;
        let mut i=0usize;
        while i<x.len()
            invariant i<=x.len()
            decreases x.len()-i
        {
            let v=x[i] as usize;
            if v > usize::MAX-count {return vec_new();}
            count=count+v;
            i=i+1;
        }
    "#,
        "[3],[],[]",
    );
    check(
        &pkg,
        &tmp.path().join("out"),
        false,
        json!([{"nodes":[0],"edges":[]},{"nodes":[7],"edges":[[0,0]]},{"nodes":[128,131],"edges":[]},{"nodes":[255,2,11],"edges":[[2,1]]}]),
        json!({"kind":"graph","max_nodes":2,"max_edges":0,"values":[0,131]}),
        json!({"source":"feature-sum","feature":0,"scale":1,"bias":0}),
    );
}

#[test]
fn scaled_tree_count_is_independent_of_clipped_hidden_state() {
    let tmp = Dir::new("tree-feature-count");
    let src = repo().join("examples/learn-stream-count");
    let pkg = tmp.path().join("teacher");
    fs::create_dir(&pkg).unwrap();
    copy_package(&src, &pkg);
    let json_file =
        |name: &str| serde_json::from_slice(&fs::read(src.join(name)).unwrap()).unwrap();
    check(
        &pkg,
        &tmp.path().join("out"),
        true,
        json_file("inputs.json"),
        json_file("domain.json"),
        json!({"source":"feature-sum","feature":0,"scale":2,"bias":1}),
    );
}

#[test]
fn reject_bad_or_missing_horizons_before_fitting() {
    let tmp = Dir::new("bad-steps");
    let pkg = repo().join("examples/learn-stream-graph");
    let inputs = tmp.path().join("bad.json");
    for invalid in [json!(null), json!(-1), json!(1.5), json!("3"), json!({})] {
        let mut row = json!({"nodes":[1],"edges":[]});
        if !invalid.is_null() {
            row["steps"] = invalid;
        }
        fs::write(
            &inputs,
            json!([row,{"nodes":[1],"edges":[],"steps":1}]).to_string(),
        )
        .unwrap();
        let out = tmp.path().join("never");
        let run = learn(
            &pkg,
            &[
                "--item",
                "flow::incoming",
                "--as",
                "flow::amounts",
                "--architecture",
                "gnn",
                "--output-length",
                "stream",
                "--max-error",
                "0",
                "--inputs",
                inputs.to_str().unwrap(),
            ],
            &out,
        );
        assert_ne!(run.code, 0);
        assert!(run.summary().contains("steps"), "{}", run.summary());
        assert!(!out.exists());
    }
}

#[test]
fn graph_edge_counts_apply_a_negative_bias_without_underflow() {
    let tmp = Dir::new("graph-edge-count");
    let pkg = graph_fixture(
        &tmp,
        r#"
        if x.len()==0 {return vec_new();}
        let count=if src.len()>=2 {src.len()-2} else {0usize};
    "#,
        "[3],[0,0,0,0,0],[0,0,0,0,0]",
    );
    let inputs = [0, 1, 2, 9, 260].map(|m| json!({"nodes":[3],"edges":vec![[0,0];m]}));
    check(
        &pkg,
        &tmp.path().join("out"),
        false,
        json!(inputs),
        json!({"kind":"graph","max_nodes":1,"max_edges":6,"values":[5]}),
        json!({"source":"edges","scale":1,"bias":-2}),
    );
}

// Exercise the selected preview on a chain far outside the finite proof domain.
fn check_deep_count(out: &Path) {
    use makoto_core::{FnId, IntTy, Ty};
    use makoto_front::{check_linked_package_as, LanguageProfile, Options};
    use makoto_interp::{Interpreter, Outcome, TreeInput, Value};
    let body = fs::read(out.join("src/tree.mkt")).unwrap();
    let spec = fs::read(out.join("src/tree.spec.mkt")).unwrap();
    let p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[
            ("src/main.mkt", b"mod tree; fn main() {}"),
            ("src/tree.mkt", &body),
            ("src/tree.spec.mkt", &spec),
        ],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program;
    let c = makoto_cgen::emit_library(&p, makoto_cgen::Mode::Release, &Default::default(), false)
        .unwrap();
    // Only the teacher and raw count need to traverse the tree. Both
    // candidates must omit the unused hidden-state fold.
    assert_eq!(c.matches("mk_descend:").count(), 2);
    assert!(!String::from_utf8_lossy(&body).contains("learnfold"));
    let id = FnId(p.fns.iter().position(|f| f.name.name == "preview").unwrap() as u32);
    let Ty::Struct(ty) = p.func(id).locals[0].ty else {
        panic!("expected a tree")
    };
    let depth = 8193;
    let mut child = None;
    for _ in 0..depth {
        let link = Value::Option(child.map(|x| Box::new(Value::Box(Box::new(x)))));
        child = Some(Value::Struct(ty, vec![Value::int(1, IntTy::U8), link]));
    }
    let tree = TreeInput::new(child.unwrap());
    let run = Interpreter::new(&p)
        .unwrap()
        .run_function(
            id,
            std::slice::from_ref(tree.value()),
            &[],
            &mut std::io::sink(),
        )
        .unwrap();
    assert!(run.contracts_ok());
    let Outcome::Returned(Value::Vec(rows, _)) = run.outcome else {
        panic!("expected a generated sequence")
    };
    assert_eq!(rows.len(), 2 * depth + 1);
    for (i, v) in rows.iter().enumerate() {
        assert_eq!(v, &Value::int((i % 256) as i128, IntTy::U8));
    }
}
