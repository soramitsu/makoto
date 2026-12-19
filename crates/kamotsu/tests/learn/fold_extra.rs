use super::*;
use serde_json::json;

// Count edges in a linked list. A missing child and a leaf child both
// contribute a zero result. Only the presence bit distinguishes them.
#[test]
fn fold_distinguishes_missing_tail_from_a_zero_valued_child() {
    let tmp = Dir::new("learn-fold-list");
    let pkg = tmp.path().join("lists");
    let inputs = tmp.path().join("lists.json");
    let out = tmp.path().join("learned");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Kamotsu.toml"),
        r#"[package]
name = "lists"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["list"]
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("src/list.spec.mkt"),
        r#"pub struct Node {
    pub tail: Option<Box<Node>>,
}

pub fn length(n: &Node) -> u8
    ensures n.tail == None ==> result == 0;

pub fn preview(n: &Node) -> u8
    ensures n.tail == None ==> result == 0;

example preview(
    Node { tail: Some(Node { tail: Some(Node { tail: Some(Node {
        tail: Some(Node { tail: Some(Node { tail: Some(Node { tail: None }) }) }),
    }) }) }) },
) admits 6;
example preview(Node { tail: None }) forbids 1;
example length(Node { tail: None }) admits 0;
example length(Node { tail: None }) forbids 1;
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("src/list.mkt"),
        r#"fn count(n: &Node, fuel: u64) -> u8
    ensures n.tail == None ==> result == 0
    decreases fuel
{
    if fuel == 0 { return 0; }
    match n.tail {
        Some(child) => {
            let size = count(&(*child), fuel - 1);
            if size == 255 { 255u8 } else { size + 1 }
        },
        None => 0u8,
    }
}

pub fn length(n: &Node) -> u8 {
    count(&n, u64::MAX)
}

pub fn preview(n: &Node) -> u8 {
    length(&n)
}
"#,
    )
    .unwrap();
    fs::write(
        &inputs,
        r#"[{"tail":null},{"tail":{"tail":null}},{"tail":{"tail":{"tail":null}}},{"tail":{"tail":{"tail":{"tail":null}}}}]"#,
    )
    .unwrap();

    // A decision tree that memorizes 0..=3 edges can also fit the rows.
    // Prefer the shorter recurrence independently of machine timings.
    success(learn(
        &pkg,
        &[
            "--item",
            "list::length",
            "--as",
            "list::preview",
            "--architecture",
            "fold",
            "--inputs",
            inputs.to_str().unwrap(),
            "--max-error",
            "0",
            "--optimize",
            "size",
        ],
        &out,
    ));
    let info = report(&out, "list::length", "list::preview");
    assert_eq!(
        info["model"]["active_features"],
        json!(["tail.result", "tail?"])
    );
    assert_eq!(info["model"]["subtree_max_error"], 0);
    assert_eq!(info["validation"]["exact"], 4);
    same_file(&pkg, &out, "src/list.spec.mkt");

    // The contract alone allows any answer on the unseen six-edge list.
    // Check the actual preview result, then its native counterpart.
    let run = kamotsu(&out, &["test", "--native"]);
    let example = run.record("example").unwrap();
    assert_eq!(example["stated_outcome_matches"], true);
    assert!(run.messages.iter().any(|m| {
        m["kind"] == "example"
            && m["name"] == example["name"]
            && m["mode"] == "native"
            && m["passed"] == true
            && m["skipped"] == false
    }));
    success(run);
}
