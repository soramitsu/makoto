//! Discover real package trees and replay their captured inputs without a network,
//! an external compiler or a change to the caller's working directory.
use super::*;
use crate::native::WorkDir;
use crate::package::frozen::tests::{edges, leaf_files, manifest, object, registry, selection, util_files, write};
use crate::package::{plan, Replacement};
use sha2::{Digest as _, Sha256};
use std::fs;

fn refused<T>(result: Result<T, LoadError>, fragments: &[&str]) {
    let Err(error) = result else { panic!("expected rejection containing {fragments:?}") };
    let text = error.diagnostics.render(&error.map);
    for part in fragments {
        assert!(text.contains(part), "missing {part:?} in {text}");
    }
}

fn app(root: &Path, dependencies: &str) {
    let text = format!(
        r#"[package]
name = "app"
version = "1.0.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[dependencies]
{dependencies}"#
    );
    write(root, &[("Kamotsu.toml", text), ("src/main.mkt", "fn main() {}\n".into())]);
}

fn generated(root: &Path, input: &str) {
    const TOOL: &[u8] = include_bytes!("../../../tests/fixtures/generator/copy.wasm");
    let inputs = BTreeMap::from([(input.to_owned(), b"pub fn answer() -> u8 { 42 }\n".to_vec())]);
    let recipe = format!(
        r#"
        [generator]
        tool="copy.wasm"
        tool_sha256="{:x}"
        inputs=["{input}"]
        inputs_sha256="{}"
        outputs=["src/out.mkt"]
    "#,
        Sha256::digest(TOOL),
        crate::generator::inputs_digest(&inputs)
    );
    write(root, &[("Kamotsu.toml", manifest("generated", "1.0.0", &["out"], "") + &recipe)]);
    fs::write(root.join("copy.wasm"), TOOL).unwrap();
    let file = root.join(input);
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    fs::write(file, &inputs[input]).unwrap();
}

#[test]
fn generation_can_bootstrap_the_first_source_but_compilation_requires_matching_bytes() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = tmp.path();
    generated(root, "input.txt");
    let first = discover_for_generate(root).unwrap();
    assert!(!root.join("src").exists());
    assert!(first.nodes["generated"].snapshot.get("src/out.mkt").is_none());
    refused(discover(root), &[ofuda::codes::MISSING_SOURCE]);
    write(
        root,
        &[
            ("Kotowari.toml", String::new()),
            ("proofs/out/answer.proof", "proof bytes".into()),
            ("proofs/out/notes.txt", "ignored".into()),
        ],
    );
    // Capture the existing proof scripts even when no src/ directory exists.
    let snapshot = generation_snapshot_without_src(root).unwrap();
    assert_eq!(snapshot.get("proofs/out/answer.proof"), Some(b"proof bytes".as_slice()));
    assert_eq!(snapshot.get("Kotowari.toml"), Some(b"".as_slice()));
    assert!(snapshot.get("proofs/out/notes.txt").is_none());
    fs::remove_file(root.join("Kotowari.toml")).unwrap();
    write(root, &[("proofs/foreign/answer.proof", "other".into())]);
    refused(discover_for_generate(root), &["does not declare module `foreign`", "proofs/foreign/answer.proof"]);
    fs::remove_file(root.join("proofs/foreign/answer.proof")).unwrap();

    write(root, &[("src/out.mkt", "stale output".into())]);
    let stale = discover(root).unwrap();
    refused(stale.nodes["generated"].check_generated(), &["src/out.mkt", "kamotsu generate"]);
    assert_eq!(fs::read(root.join("src/out.mkt")).unwrap(), b"stale output");
    fs::copy(root.join("input.txt"), root.join("src/out.mkt")).unwrap();
    let graph = discover(root).unwrap();
    let node = &graph.nodes["generated"];
    node.check_generated().unwrap();
    let identity = plan::source_digest(node);
    fs::write(root.join("input.txt"), b"changed after capture").unwrap();
    node.check_generated().unwrap();
    assert_eq!(plan::source_digest(node), identity);
    let changed = discover(root).unwrap();
    assert_ne!(plan::source_digest(&changed.nodes["generated"]), identity);
    refused(changed.nodes["generated"].check_generated(), &["input SHA-256 mismatch"]);
}

#[test]
fn a_generator_input_shared_with_the_inventory_must_match_the_captured_source() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = tmp.path();
    generated(root, "src/input.mkt");
    let snapshot = ofuda::scan(root).unwrap();
    let read = |path: &str| fs::read(root.join(path)).map_err(|e| e.to_string());
    Node::from_snapshot(root, snapshot.clone(), read).unwrap();
    fs::write(root.join("src/input.mkt"), b"different").unwrap();
    refused(
        Node::from_snapshot(root, snapshot, read),
        &["src/input.mkt", "changed while taking the compiler snapshot"],
    );
}

#[test]
fn a_diamond_selects_one_directory_and_explains_conflicting_routes() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = tmp.path().join("app");
    let leaf = tmp.path().join("leaf");
    let util = tmp.path().join("util");
    write(&leaf, &leaf_files("1.0.0"));
    write(&util, &util_files());
    app(&root, "leaf={path=\"../leaf\"}\nutil={path=\"../util\"}\n");
    let graph = discover(&root).unwrap();
    assert_eq!(graph.topological_order(), ["leaf", "util", "app"]);
    assert_eq!(graph.nodes["app"].edges[1].line, 9);
    write(&tmp.path().join("second"), &leaf_files("2.0.0"));
    app(&root, "leaf={path=\"../second\"}\nutil={path=\"../util\"}\n");
    refused(
        discover(&root),
        &[
            "resolved to two different directories",
            "app -> leaf",
            "app -> util -> leaf",
            "Kamotsu.toml:8:",
            "Kamotsu.toml:9:",
        ],
    );
    app(&root, "leaf={path=\"../leaf\"}\nother={path=\"../leaf\"}\n");
    refused(discover(&root), &["dependency key `other` does not match package `leaf`", "app -> other"]);
    app(&root, "util={path=\"../util\"}\n");
    write(&leaf, &[("Kamotsu.toml", manifest("leaf", "1.0.0", &["leaf"], "util={path=\"../util\"}"))]);
    refused(discover(&root), &["local dependency cycle", "app -> util -> leaf -> util"]);
    fs::write(leaf.join("Kamotsu.toml"), "[").unwrap();
    refused(discover(&root), &["while reading", "app -> util -> leaf"]);
}

#[test]
fn linked_module_ownership_includes_companions_and_case_folded_paths() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = tmp.path().join("app");
    let leaf = tmp.path().join("leaf");
    let other = tmp.path().join("other");
    app(&root, "leaf={path=\"../leaf\"}\nother={path=\"../other\"}\n");
    write(&leaf, &leaf_files("1.0.0"));
    write(&other, &[("Kamotsu.toml", manifest("other", "1.0.0", &["leaf"], "")), ("src/leaf.mkt", String::new())]);
    refused(discover(&root), &["owned by both", "app -> leaf", "app -> other"]);
    // Case variants live in distinct package directories, including on Windows.
    fs::remove_file(other.join("src/leaf.mkt")).unwrap();
    write(&other, &[("Kamotsu.toml", manifest("other", "1.0.0", &["Leaf"], ""))]);
    refused(discover(&root), &["missing src/Leaf.mkt", "app -> other"]);
    write(&other, &[("src/Leaf.mkt", String::new())]);
    refused(discover(&root), &[ofuda::codes::CASE_COLLISION, "src/Leaf.mkt", "src/leaf.mkt"]);
    app(&root, "leaf={path=\"../leaf\"}\n");
    write(&root, &[("src/leaf.spec.mkt", String::new())]);
    refused(discover(&root), &["src/leaf.spec.mkt", "shadows module `leaf`", "app -> leaf"]);
    fs::remove_file(root.join("src/leaf.spec.mkt")).unwrap();
    fs::rename(root.join("src/main.mkt"), root.join("src/lib.mkt")).unwrap();
    refused(discover(&root), &[makoto_front::codes::UNSUPPORTED_LIBRARY, makoto_front::codes::NO_ROOT_MODULE]);
}

#[test]
fn mixed_replay_checks_both_editable_identity_and_rehashed_manifest_contents() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let control = tmp.path().join("app");
    app(&control, "util={registry=\"example\",version=\"^2\"}\n");
    let store = sources::store(&control);
    let leaf = object(&store, "leaf", "example", &leaf_files("1.0.0"));
    let util = object(&store, "util", "example", &util_files());
    let table = edges(&[
        ("app", &[("util", registry("^2"))]),
        ("util", &[("leaf", DependencyRequest::Path("../leaf".into()))]),
        ("leaf", &[]),
    ]);
    let lock = SourceLock::new_editable(
        "app",
        vec!["app".into()],
        BTreeMap::from([("leaf".into(), leaf), ("util".into(), util)]),
        table,
        selection(b"index", "", &[("leaf", "1.0.0"), ("util", "2.0.0")]),
    )
    .unwrap();
    fs::write(control.join(sources::LOCK_FILE), lock.bytes().unwrap()).unwrap();
    for graph in [discover(&control).unwrap(), discover_for_generate(&control).unwrap()] {
        assert_eq!(graph.topological_order(), ["leaf", "util", "app"]);
        assert_eq!(graph.source_lock.as_ref(), Some(&lock));
    }

    // Each edit leaves the store untouched. Replay must compare claims with
    // the actual nodes even when every pinned object's byte digest matches.
    let mut changed = lock.clone();
    changed.root = "other".into();
    refused(mixed_graph(&changed, &store, &control), &["declares package `app`", "selects root `other`"]);
    changed = lock.clone();
    changed.editable.push("unused".into());
    refused(mixed_graph(&changed, &store, &control), &["editable packages", "unused"]);
    changed = lock.clone();
    changed.registry.as_mut().unwrap().versions.insert("leaf".into(), "1.0.1".into());
    refused(mixed_graph(&changed, &store, &control), &["selected leaf 1.0.1", "declares 1.0.0"]);
    changed = lock.clone();
    changed.edges.get_mut("util").unwrap().clear();
    refused(mixed_graph(&changed, &store, &control), &["edges for `util` differ"]);
    changed = lock.clone();
    changed.packages.remove("leaf");
    refused(mixed_graph(&changed, &store, &control), &["no pin for `leaf`"]);
    changed = lock.clone();
    changed.edges.insert("extra".into(), BTreeMap::new());
    refused(mixed_graph(&changed, &store, &control), &["unreachable from `app`"]);

    let replacement = tmp.path().join("candidate");
    let request = Replacement { package: "util".into(), directory: replacement.clone() };
    write(&replacement, &[("Kamotsu.toml", manifest("util", "3.0.0", &["util"], "")), ("src/util.mkt", String::new())]);
    refused(
        discover_replaced(&control, std::slice::from_ref(&request)),
        &["does not admit", "dependencies.util.version", "3.0.0"],
    );
    write(&replacement, &[("Kamotsu.toml", manifest("util", "2.1.0", &["util"], ""))]);
    let selected = discover_replaced(&control, &[request]).unwrap();
    assert_eq!(selected.topological_order(), ["util", "app"]);
    assert_eq!(selected.replaced[0].new_version, "2.1.0");
    assert_eq!(selected.replaced[0].old.as_ref().unwrap().version, "2.0.0");
    assert_eq!(fs::read(control.join(sources::LOCK_FILE)).unwrap(), lock.bytes().unwrap());
}

#[test]
fn replacement_errors_identify_the_rejected_selection_before_compilation() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = tmp.path().join("app");
    let dir = tmp.path().join("candidate");
    app(&root, "leaf={path=\"../leaf\"}\n");
    write(&tmp.path().join("leaf"), &leaf_files("1.0.0"));
    let request = |name: &str| Replacement { package: name.into(), directory: dir.clone() };
    let replace = || discover_replaced(&root, &[request("leaf")]);
    refused(discover_replaced(&root, &[request("app")]), &["root of this build"]);
    refused(replace(), &["cannot open the replacement for `leaf`"]);
    write(&dir, &[("Kamotsu.toml", "[".into()), ("src/leaf.mkt", String::new())]);
    refused(replace(), &["while reading the replacement for `leaf`"]);
    write(&dir, &[("Kamotsu.toml", manifest("other", "1.0.0", &["leaf"], ""))]);
    refused(replace(), &["holds package `other`", "declares [package].name"]);
    refused(discover_replaced(&root, &[request("other")]), &["unused", "no package reached from `app`"]);
    let binary = "[package]\nname=\"leaf\"\nversion=\"1.0.0\"\nedition=\"2027\"\n[toolchain]\nmakoto=\"0.1.0\"\n";
    write(&dir, &[("Kamotsu.toml", binary.into())]);
    refused(replace(), &["not a source library", "declare its modules"]);
    let library = manifest("leaf", "2.0.0", &["leaf"], "");
    // A toolchain this build does not build (it builds 0.1.0 and 0.2.0).
    write(&dir, &[("Kamotsu.toml", library.replace("makoto = \"0.1.0\"", "makoto = \"0.3.0\""))]);
    refused(replace(), &["requires Makoto toolchain 0.3.0", "while reading the replacement for `leaf`"]);
    write(&dir, &[("Kamotsu.toml", library)]);
    refused(discover_replaced(&root, &[request("leaf"), request("leaf")]), &["names `leaf` more than once"]);
    let replaced = replace().unwrap();
    assert_eq!(replaced.replaced.len(), 1);
    let record = &replaced.replaced[0];
    assert_eq!(record.directory, dir.canonicalize().unwrap());
    assert_ne!(record.old.as_ref().unwrap().source, record.new_source);
}
