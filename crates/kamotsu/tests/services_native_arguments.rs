//! A proof-gated native test for owned example inputs and active enum fields.
mod common;

use common::{Dir, NATIVE_RELEASE_TOOLS, assert_qualifications, kamotsu_without_lean, require};
use std::fs;

#[test]
#[ignore = "requires the host native release tools"]
fn nonempty_vector_examples_run_without_source_heap_calls() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let dir = Dir::new("vector-examples");
    let pkg = dir.path();
    fs::create_dir(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Kamotsu.toml"),
        r#"
        [package]
        name = "vector-examples"
        version = "0.1.0"
        edition = "2027"
        [toolchain]
        makoto = "0.2.0"
        proof_profile = "makoto-linear/4"
        [capabilities]
        io = true
        alloc = true
        "#,
    )
    .unwrap();
    fs::write(pkg.join("src/main.mkt"), "mod service; fn main() {}").unwrap();
    fs::write(
        pkg.join("src/service.mkt"),
        "pub fn check(req: Request) -> Result<Request, AllocError> { Ok(req) }",
    )
    .unwrap();
    fs::write(
        pkg.join("src/service.spec.mkt"),
        r#"
        pub struct Request { pub method: u8, pub path: Vec<u8>, pub body: Vec<u8> }
        pub fn check(req: Request) -> Result<Request, AllocError>
            ensures is_ok(result);
        example check(Request { method: 1, path: [47, 120], body: [] })
            == Ok(Request { method: 1, path: [47, 120], body: [] });
        example check(Request { method: 1, path: [47, 120], body: [] })
            != Err(AllocError);
        "#,
    )
    .unwrap();
    let run = kamotsu_without_lean(pkg, &["test", "--native"]);
    assert_eq!(run.code, 0, "{}", run.summary());
    assert!(
        !run.messages.iter().any(|m| m["code"] == "K0506"),
        "{}",
        run.summary()
    );
    let examples: Vec<_> = run
        .messages
        .iter()
        .filter(|m| m["kind"] == "example" && m["mode"] == "native")
        .collect();
    assert_eq!(examples.len(), 2, "{}", run.summary());
    assert_ne!(examples[0]["name"], examples[1]["name"]);
    assert!(
        examples
            .iter()
            .all(|m| m["passed"] == true && m["skipped"] == false),
        "{}",
        run.summary()
    );
}

#[test]
fn native_example_qualification_requires_the_compiler() {
    assert_qualifications(
        &["nonempty_vector_examples_run_without_source_heap_calls"],
        &[&NATIVE_RELEASE_TOOLS],
    );
}
