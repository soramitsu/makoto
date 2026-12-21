use super::*;
use makoto_front::{check_linked_package_as, LanguageProfile, Options};
use std::collections::BTreeSet;

fn checked(src: &str) -> Program {
    check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", src.as_bytes())],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program
}

fn id(p: &Program, name: &str) -> FnId {
    FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32)
}

fn graph(values: Json) -> Json {
    json!({"kind":"graph", "max_nodes":2, "max_edges":2, "values":values})
}

fn tree(values: Json) -> Json {
    json!({"kind":"tree", "max_nodes":3, "values":values})
}

#[test]
fn domain_schema_is_strict_and_rejects_vacuous_domains() {
    for bytes in [
        r#"{"kind":"tree","max_nodes":1,"max_nodes":2,"values":[1]}"#,
        r#"{"kind":"tree","kind":"graph","max_nodes":1,"values":[1]}"#,
        r#"{"kind":"tree","max_nodes":1,"max_edges":1,"values":[1]}"#,
        r#"{"kind":"graph","max_nodes":1,"values":[1]}"#,
        r#"{"kind":"graph","max_nodes":1,"max_edges":17,"values":[1]}"#,
        r#"{"kind":"graph","max_nodes":1,"max_edges":0,"values":[256]}"#,
        r#"{"kind":"tree","max_nodes":0,"values":[1]}"#,
        r#"{"kind":"tree","max_nodes":1,"values":[]}"#,
        r#"{"kind":"tree","max_nodes":1,"values":[0,0]}"#,
    ] {
        assert!(parse(bytes.as_bytes()).is_err(), "{bytes}");
    }
    let input = graph(json!([1, 2]));
    assert_eq!(parse(&serde_json::to_vec(&input).unwrap()).unwrap(), input);
}

const GRAPH: &str = r#"
fn exact(x:&[u8], src:&[u32], dst:&[u32], edge:&[u8]) -> Vec<[u8; 2]>
    uses alloc
{
    let mut out:Vec<[u8; 2]>=vec_new();
    if src.len() > 0 {
        let ready=vec_try_reserve(&mut out,1);
        if ready {vec_push(&mut out, [x[0], edge[0]]);}
    }
    out
}
fn preview(x:&[u8], src:&[u32], dst:&[u32], edge:&[u8]) -> Vec<[u8; 2]>
    uses alloc
{
    let mut out:Vec<[u8; 2]>=vec_new();
    let ready=vec_try_reserve(&mut out,8);
    if ready && src.len() > 0 {vec_push(&mut out, [x[0], edge[0]]);}
    out
}
fn main() {}
"#;

#[test]
fn graph_enumerates_ordered_edges_features_and_empty_rows_ignoring_capacity() {
    let p = checked(GRAPH);
    let raw = graph(json!([0, 1]));
    let domain: Domain = serde_json::from_value(raw.clone()).unwrap();
    let plan = domain.plan(&p, id(&p, "exact")).unwrap();
    let all = plan
        .cases()
        .map(|args| plan.describe(&args).to_string())
        .collect::<BTreeSet<_>>();
    // 2*(1+2+4) for one node, 4*(1+8+64) for two.
    assert_eq!(all.len(), 306);
    assert!(all.contains(
        &json!({"nodes":[[1],[0]],"edges":[[0,0],[0,0]],"edge_features":[[1],[0]]}).to_string()
    ));
    let info = prove(&p, id(&p, "exact"), id(&p, "preview"), &raw).unwrap();
    assert_eq!(info["inputs"], 306);
    assert_eq!(info["output_rows"], 300);
    assert_eq!(info["coordinates"], 600);
    assert_eq!(info["domain"], raw);
    assert_ne!(info["teacher_digest"], info["candidate_digest"]);
}

#[test]
fn graph_covers_each_feature_independently_without_edges() {
    let p = checked(
        r#"
        fn exact(x: &[u8], y: &[u8], src: &[u32], dst: &[u32]) -> Vec<u8>
            uses alloc { vec_new() }
        fn preview(x: &[u8], y: &[u8], src: &[u32], dst: &[u32]) -> Vec<u8>
            uses alloc { vec_new() }
        fn main() {}
    "#,
    );
    let input = json!({"kind":"graph", "max_nodes":2,"max_edges":0,"values":[4,7]});
    let spec: Domain = serde_json::from_value(input.clone()).unwrap();
    let plan = spec.plan(&p, id(&p, "exact")).unwrap();
    let all = plan
        .cases()
        .map(|args| plan.describe(&args).to_string())
        .collect::<BTreeSet<_>>();
    assert_eq!(all.len(), 4 + 16);
    assert!(all.contains(&json!({"nodes":[[4,7],[7,4]],"edges":[]}).to_string()));
    let info = prove(&p, id(&p, "exact"), id(&p, "preview"), &input).unwrap();
    assert_eq!(info["inputs"], 20);
    assert_eq!(info["coordinates"], 0);
}

#[test]
fn graph_mutations_report_a_new_case_and_check_exact_lengths() {
    for change in ["src.len() > 1", "src.len() > 0 && edge[0] != 9"] {
        let p = checked(&GRAPH.replace("ready && src.len() > 0", &format!("ready && {change}")));
        let err = prove(&p, id(&p, "exact"), id(&p, "preview"), &graph(json!([9]))).unwrap_err();
        assert!(
            err.contains("counterexample")
                && err.contains("teacher returned 1 rows")
                && err.contains("edge_features"),
            "{err}"
        );
    }
    let p = checked(&GRAPH.replace(
        "ready && src.len() > 0 {vec_push(&mut out, [x[0], edge[0]]);",
        "ready && src.len() > 0 {vec_push(&mut out, [x[0], 0]);",
    ));
    let check = |values| prove(&p, id(&p, "exact"), id(&p, "preview"), &graph(values));
    check(json!([0])).unwrap();
    let err = check(json!([0, 9])).unwrap_err();
    assert!(
        err.contains("counterexample") && err.contains("row 0") && err.contains("[9]"),
        "{err}"
    );
}

const TREE: &str = r#"
struct Node { x:i8, left:Option<Box<Node>>, flag:bool, right:Option<Box<Node>> }
fn exact(n:&Node) -> Result<Vec<u8>, AllocError> uses alloc { Ok(vec_new()) }
fn preview(n:&Node) -> Result<Vec<u8>, AllocError> uses alloc {
    if n.flag && n.x < 0 { return Err(AllocError); }
    Ok(vec_new())
}
fn main() {}
"#;

#[test]
fn tree_covers_all_ordered_shapes_payloads_and_boolean_values() {
    let p = checked(TREE);
    let input = tree(json!([0, 1]));
    let spec: Domain = serde_json::from_value(input.clone()).unwrap();
    let plan = spec.plan(&p, id(&p, "exact")).unwrap();
    let all = plan
        .cases()
        .map(|args| plan.describe(&args).to_string())
        .collect::<BTreeSet<_>>();
    // Four labels per node, Catalan shapes of sizes 1 through 3.
    assert_eq!(all.len(), 4 + 2 * 16 + 5 * 64);
    let check = |input| prove(&p, id(&p, "exact"), id(&p, "preview"), &input);
    assert_eq!(check(input).unwrap()["inputs"], 356);
    let err = check(tree(json!([-1]))).unwrap_err();
    assert!(
        err.contains("allocation failed") && err.contains("true") && err.contains("-1"),
        "{err}"
    );
    assert!(check(tree(json!([128]))).is_err());
    assert!(check(graph(json!([1]))).is_err());
    let p = checked(&TREE.replace(", right:Option<Box<Node>>", ""));
    let info = prove(&p, id(&p, "exact"), id(&p, "preview"), &tree(json!([1]))).unwrap();
    assert_eq!(info["inputs"], 2 + 4 + 8);
}

#[test]
fn oversized_domains_are_rejected_before_enumeration() {
    let p = checked(GRAPH);
    let input = json!({"kind":"graph","max_nodes":16,"max_edges":16,"values":[0,1,2,3,4,5,6]});
    let err = prove(&p, id(&p, "exact"), id(&p, "preview"), &input).unwrap_err();
    assert!(err.contains("65536"), "{err}");
    let p = checked(TREE);
    let input = json!({"kind":"tree","max_nodes":16,"values":(0..100).collect::<Vec<_>>()});
    let err = prove(&p, id(&p, "exact"), id(&p, "preview"), &input).unwrap_err();
    assert!(err.contains("65536"), "{err}");
}

#[test]
fn even_equal_results_fail_when_the_contract_fails() {
    let src = r#"
    struct Chain { x:u8, next:Option<Box<Chain>> }
    fn exact(n:&Chain) -> Vec<u8> uses alloc { vec_new() }
    fn preview(n:&Chain) -> Vec<u8> uses alloc ensures result.len() > 0 { vec_new() }
    fn main() {}
    "#;
    let p = checked(src);
    let err = prove(&p, id(&p, "exact"), id(&p, "preview"), &tree(json!([1]))).unwrap_err();
    assert!(err.contains("checks"), "{err}");
}

#[test]
fn horizons_form_a_checked_cartesian_product_and_appear_in_counterexamples() {
    for (source, tail, mut input, base) in [
        (GRAPH, "edge:&[u8]", graph(json!([0, 1])), 306),
        (TREE, "n:&Node", tree(json!([0, 1])), 356),
    ] {
        let p = checked(&source.replace(tail, &format!("{tail}, steps:usize")));
        let spec: Domain = serde_json::from_value(input.clone()).unwrap();
        assert!(spec.plan(&p, id(&p, "exact")).is_err());
        for invalid in [
            json!(null),
            json!([]),
            json!([-1]),
            json!([1, 1]),
            json!([0.5]),
        ] {
            input["steps"] = invalid;
            assert!(parse(&serde_json::to_vec(&input).unwrap()).is_err());
        }
        input["steps"] = json!([0, 257, usize::MAX]);
        let raw = parse(&serde_json::to_vec(&input).unwrap()).unwrap();
        assert_eq!(raw, input);
        let spec: Domain = serde_json::from_value(raw).unwrap();
        let old = checked(source);
        assert!(spec.plan(&old, id(&old, "exact")).is_err());
        let plan = spec.plan(&p, id(&p, "exact")).unwrap();
        let mut unique = BTreeSet::new();
        for (i, args) in plan.cases().enumerate() {
            let data = plan.describe(&args);
            assert_eq!(data["steps"], input["steps"][i % 3]);
            assert!(data
                .get(if input["kind"] == "tree" {
                    "tree"
                } else {
                    "nodes"
                })
                .is_some());
            assert!(unique.insert(data.to_string()));
        }
        assert_eq!(unique.len(), 3 * base);
        assert_eq!(plan.count, unique.len());
        input["steps"] = json!((0..256).collect::<Vec<_>>());
        let large: Domain = serde_json::from_value(input).unwrap();
        assert!(large.plan(&p, id(&p, "exact")).is_err());
    }
}

#[test]
fn shared_outcomes_cover_asymmetric_allocations_and_trees() {
    let p = checked(GRAPH);
    let mut raw = graph(json!([0, 1]));
    raw["allocation"] = json!("all");
    let proof = prove(&p, id(&p, "exact"), id(&p, "preview"), &raw).unwrap();
    // For empty edge lists only the candidate asks for an allocation.
    assert_eq!(proof["inputs"], 306);
    assert_eq!(proof["paths"], 612);
    assert_eq!(proof["output_rows"], 300);
    assert_eq!(proof["max_queries"], 1);
    let mut input = tree(json!([0]));
    input["allocation"] = json!("all");
    let p = checked(&TREE.replace(
        "if n.flag && n.x < 0",
        "let mut v:Vec<u8>=vec_new(); let ok=vec_try_reserve(&mut v,1); if !ok",
    ));
    let error = prove(&p, id(&p, "exact"), id(&p, "preview"), &input).unwrap_err();
    assert!(
        error.contains("failures [0]") && error.contains("only candidate returned AllocError"),
        "{error}"
    );
    input["allocation"] = json!("sometimes");
    assert!(parse(input.to_string().as_bytes()).is_err());
}
