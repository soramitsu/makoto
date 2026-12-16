//! R14 (`kotowari/05-toolchain.md` §3.2): a package with `strict_dependencies = true` names
//! only packages it declares (`K0008`), and its public surface exposes only packages it
//! declares with `visibility = "public"` (`K0009`); `check --strict-dependencies` measures
//! both over a whole graph; and a graph that does not opt in compiles exactly as before.

mod common;

use common::{kamotsu, repo, Dir, Run};
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Package `name` under `base`: a binary when `files` has `src/main.mkt`, otherwise a library
/// whose one module is `name`. A dependency is `"c"` or `"c=public"`.
fn write(base: &Path, name: &str, strict: bool, deps: &[&str], files: &[(&str, &str)]) -> PathBuf {
    let dir = base.join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).unwrap();
    let mut manifest = format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n");
    if strict {
        manifest.push_str("strict_dependencies = true\n");
    }
    manifest.push_str("[toolchain]\nmakoto = \"0.1.0\"\n");
    if !files.iter().any(|(p, _)| *p == "src/main.mkt") {
        manifest.push_str(&format!("[library]\nmodules = [\"{name}\"]\n"));
    }
    if !deps.is_empty() {
        manifest.push_str("[dependencies]\n");
        for d in deps {
            match d.split_once('=') {
                Some((dep, visibility)) => manifest.push_str(&format!("{dep} = {{ path = \"../{dep}\", visibility = \"{visibility}\" }}\n")),
                None => manifest.push_str(&format!("{d} = {{ path = \"../{d}\" }}\n")),
            }
        }
    }
    fs::write(dir.join("Kamotsu.toml"), manifest).unwrap();
    for (path, text) in files {
        fs::write(dir.join(path), text).unwrap();
    }
    dir
}

const C_SPEC: &str = "pub struct S { pub v: u8 }\n\
                      pub enum W { A, B }\n\
                      pub const N: usize = 2;\n\
                      pub const K: u8 = 1;\n\
                      pub spec fn one() -> int { 1 }\n\
                      pub spec fn ok(x: u8) -> bool { x < 10 }\n\
                      pub fn make() -> S ensures result.v == 1;\n\
                      pub fn k() -> u8 ensures result == 1;\n";
const C_IMPL: &str = "pub fn make() -> S { S { v: 1 } }\npub fn k() -> u8 { 1 }\n";
const B_IMPL: &str = "use c::W;\npub fn make() -> c::S { c::make() }\npub fn get() -> W { W::A }\n";

fn c(base: &Path) -> PathBuf {
    write(base, "c", false, &[], &[("src/c.mkt", C_IMPL), ("src/c.spec.mkt", C_SPEC)])
}

/// A `c` with types and constants only. The runs that must pass the ordinary check use it:
/// the default specification policy asks every public executable function for a spec-file
/// contract and examples.
fn c_types(base: &Path) -> PathBuf {
    write(base, "c", false, &[], &[("src/c.mkt", "pub struct S { pub v: u8 }\npub const K: u8 = 1;\n")])
}

/// The diagnostics of loading `dir`: code, file and message plus notes.
fn diagnostics(dir: &Path) -> Vec<(String, String, String)> {
    match kamotsu::load(dir) {
        Ok(_) => Vec::new(),
        Err(e) => e
            .diagnostics
            .iter()
            .map(|d| {
                let file = e.map.file(d.span.file).map(|f| f.path.clone()).unwrap_or_default();
                (d.code.clone(), file, format!("{} {:?}", d.message, d.notes))
            })
            .collect(),
    }
}

fn accepted(dir: &Path, what: &str) {
    let d = diagnostics(dir);
    assert!(d.is_empty(), "{what}: expected acceptance, got {d:#?}");
}

/// Every diagnostic has `code`; returns (file, message).
fn refused(dir: &Path, code: &str, what: &str) -> Vec<(String, String)> {
    let d = diagnostics(dir);
    assert!(!d.is_empty() && d.iter().all(|(c, _, _)| c == code), "{what}: expected only {code}, got {d:#?}");
    d.into_iter().map(|(_, f, m)| (f, m)).collect()
}

#[test]
fn a_strict_package_names_only_declared_packages() {
    let tmp = Dir::new("undeclared");
    c(tmp.path());
    write(tmp.path(), "b", false, &["c"], &[("src/b.mkt", B_IMPL)]);
    let main_m = "mod m;\nfn main() -> u8 { m::f() }\n";
    let cases: &[(&str, &[(&str, &str)], &str, &str)] = &[
        ("use", &[("src/main.mkt", "use c::S;\nfn main() -> u8 { let s: S = b::make(); s.v }\n")], "src/main.mkt", "c::S"),
        ("qualified path", &[("src/main.mkt", "fn main() -> u8 { let s: c::S = b::make(); s.v }\n")], "src/main.mkt", "c::S"),
        ("mod item", &[("src/main.mkt", "mod c;\nfn main() -> u8 { let s = b::make(); s.v }\n")], "src/main.mkt", "module c"),
        (
            "spec file",
            &[("src/main.mkt", main_m), ("src/m.mkt", "pub fn f() -> u8 { 1 }\n"), ("src/m.spec.mkt", "pub fn f() -> u8 ensures result == c::K;\n")],
            "src/m.spec.mkt",
            "c::K",
        ),
        (
            "proof file",
            &[("src/main.mkt", main_m), ("src/m.mkt", "pub fn f() -> u8 { 1 }\n"), ("src/m.proof.mkt", "lemma l() ensures c::one() == 1 {}\n")],
            "src/m.proof.mkt",
            "c::one",
        ),
        ("pattern", &[("src/main.mkt", "use c::W;\nfn main() -> u8 { match b::get() { W::A => 1, W::B => 2 } }\n")], "src/main.mkt", "c::W"),
    ];
    for (what, files, file, item) in cases {
        let a = write(tmp.path(), "a", true, &["b"], files);
        let mut found = diagnostics(&a);
        if *what == "spec file" {
            // A spec file is public surface, so naming `c` there also exposes it, and declaring
            // `c` is not enough: it must be public.
            let exposure = found.iter().position(|d| d.0 == "K0009").unwrap_or_else(|| panic!("{found:#?}"));
            found.remove(exposure);
            write(tmp.path(), "a", true, &["b", "c"], files);
            refused(&a, "K0009", what);
            write(tmp.path(), "a", true, &["b", "c=public"], files);
            accepted(&a, what);
        } else {
            write(tmp.path(), "a", true, &["b", "c"], files);
            accepted(&a, what);
        }
        assert_eq!(found.len(), 1, "{what}: one finding per module and target: {found:#?}");
        let (code, at, message) = &found[0];
        assert_eq!((code.as_str(), at.as_str()), ("K0008", *file), "{what}: {message}");
        assert!(message.contains(&format!("`{item}` is owned by package `c`, which `a` does not declare")), "{what}: {message}");
        assert!(message.contains("a → b → c") && message.contains("Kamotsu.toml"), "{what}: {message}");
        if *what == "pattern" {
            // The import and both variant patterns.
            assert!(message.contains("3 references name items of `c` in module `main`"), "{message}");
        }
        write(tmp.path(), "a", false, &["b"], files);
        accepted(&a, what);
    }
    // Selecting a field of a value whose type is inferred names nothing.
    let a = write(tmp.path(), "a", true, &["b"], &[("src/main.mkt", "fn main() -> u8 { let s = b::make(); s.v }\n")]);
    accepted(&a, "field of an inferred type");
}

#[test]
fn a_strict_public_surface_exposes_only_public_dependencies() {
    let tmp = Dir::new("exposure");
    c(tmp.path());
    let id = "pub fn id() -> u8 { 1 }\n";
    let cases: &[(&str, &[(&str, &str)], &str, &str)] = &[
        ("pub signature", &[("src/b.mkt", "pub fn get(s: c::S) -> u8 { s.v }\n")], "b::get", "c::S"),
        ("private alias", &[("src/b.mkt", "type Wire = c::S;\npub fn get(s: Wire) -> u8 { s.v }\n")], "b::get", "c::S"),
        ("private field of a pub struct", &[("src/b.mkt", "pub struct P { s: c::S }\n")], "b::P", "c::S"),
        ("array length", &[("src/b.mkt", "pub fn get(a: [u8; c::N]) -> u8 { a[0] }\n")], "b::get", "c::N"),
        ("pub constant initializer", &[("src/b.mkt", "pub const M: usize = c::N + 1;\n")], "b::M", "c::N"),
        ("unfoldable pub spec fn", &[("src/b.mkt", "pub spec fn g() -> int { c::one() }\n")], "b::g", "c::one"),
        ("requires clause", &[("src/b.mkt", "pub fn get(x: u8) -> u8 requires c::ok(x) { x }\n")], "b::get", "c::ok"),
        ("example in the spec file", &[("src/b.mkt", id), ("src/b.spec.mkt", "example c::k() == 1;\n")], "an example in the spec file of `b`", "c::k"),
        ("unused use in the spec file", &[("src/b.mkt", id), ("src/b.spec.mkt", "use c::S;\n")], "use c::S", "c::S"),
        ("public lemma statement", &[("src/b.mkt", id), ("src/b.proof.mkt", "pub lemma l(s: c::S) ensures s.v == s.v {}\n")], "b::l", "c::S"),
    ];
    for (what, files, declaration, item) in cases {
        let b = write(tmp.path(), "b", true, &["c"], files);
        let found = refused(&b, "K0009", what);
        assert_eq!(found.len(), 1, "{what}: {found:#?}");
        let (at, message) = &found[0];
        assert!(at.starts_with("src/b."), "{what}: {at}");
        assert!(
            message.contains(&format!("`{declaration}`, in the public surface of `b`, exposes `{item}`")) && message.contains("visibility = \"public\""),
            "{what}: {message}"
        );
        write(tmp.path(), "b", true, &["c=public"], files);
        accepted(&b, what);
        write(tmp.path(), "b", false, &["c"], files);
        accepted(&b, what);
    }

    // A private alias of B that names another package's alias: B's alias is opened, `q`'s is
    // recorded and followed, and both owners must be public.
    alias_chain(tmp.path());
    let files: &[(&str, &str)] = &[("src/b.mkt", "type Local = q::Wire;\npub fn get(x: Local) -> u8 { x.v }\n")];
    let wire = "`b::get`, in the public surface of `b`, exposes `q::Wire` through b::get → b::Local → q::Wire, owned by package `q`";
    let token = "`b::get`, in the public surface of `b`, exposes `r::Token` through b::get → b::Local → q::Wire → r::Token, owned by package `r`";
    let b = write(tmp.path(), "b", true, &["q", "r"], files);
    let found = refused(&b, "K0009", "own alias of a foreign alias");
    assert_eq!(found.len(), 2, "{found:#?}");
    assert!(found[0].1.starts_with(wire), "{}", found[0].1);
    assert!(found[1].1.starts_with(token), "{}", found[1].1);
    write(tmp.path(), "b", true, &["q=public", "r"], files);
    let found = refused(&b, "K0009", "own alias of a foreign alias, q public");
    assert_eq!(found.len(), 1, "{found:#?}");
    assert!(found[0].1.starts_with(token), "{}", found[0].1);
    write(tmp.path(), "b", true, &["q=public", "r=public"], files);
    accepted(&b, "own alias of a foreign alias, both public");
}

#[test]
fn an_alias_is_followed_to_its_owner_and_the_route_is_reported() {
    let tmp = Dir::new("alias-chain");
    alias_chain(tmp.path());
    let files: &[(&str, &str)] = &[("src/p.mkt", "pub type Packet = q::Wire;\n")];
    // The alias is `q`'s item, and it denotes `r`'s item: both are exposed.
    let wire = "`p::Packet`, in the public surface of `p`, exposes `q::Wire`, owned by package `q`";
    let token = "`p::Packet`, in the public surface of `p`, exposes `r::Token` through p::Packet → q::Wire → r::Token, owned by package `r`";
    let cases: &[(&[&str], &[&str])] = &[
        (&["q"], &[wire, token]),
        (&["q", "r"], &[wire, token]),
        (&["q", "r=public"], &[wire]),
        (&["q=public"], &[token]),
        (&["q=public", "r=public"], &[]),
    ];
    for (deps, expected) in cases {
        let p = write(tmp.path(), "p", true, deps, files);
        if expected.is_empty() {
            accepted(&p, "alias chain with both owners public");
            continue;
        }
        let found = refused(&p, "K0009", "alias chain");
        assert_eq!(found.len(), expected.len(), "{deps:?}: {found:#?}");
        for ((_, message), want) in found.iter().zip(expected.iter()) {
            assert!(message.starts_with(want), "{deps:?}: {message}");
        }
    }
    // A signature that names the alias reaches the same items.
    let p = write(tmp.path(), "p", true, &["q"], &[("src/p.mkt", "pub fn get(x: q::Wire) -> u8 { x.v }\n")]);
    let found = refused(&p, "K0009", "alias in a signature");
    assert_eq!(found.len(), 2, "{found:#?}");
    assert!(found[0].1.contains("exposes `q::Wire`, owned by package `q`"), "{}", found[0].1);
    assert!(found[1].1.contains("exposes `r::Token` through p::get → q::Wire → r::Token"), "{}", found[1].1);
}

/// `r` with a struct, and `q` with a public alias of it.
fn alias_chain(base: &Path) {
    write(base, "r", false, &[], &[("src/r.mkt", "pub struct Token { pub v: u8 }\n")]);
    write(base, "q", false, &["r"], &[("src/q.mkt", "pub type Wire = r::Token;\n")]);
}

#[test]
fn bodies_proof_steps_private_items_and_implementation_examples_are_not_surface() {
    let tmp = Dir::new("not-surface");
    c(tmp.path());
    let cases: &[(&str, &[(&str, &str)])] = &[
        ("private function", &[("src/b.mkt", "fn helper(s: c::S) -> u8 { s.v }\npub fn id() -> u8 { 1 }\n")]),
        ("executable body", &[("src/b.mkt", "pub fn get() -> u8 { let s: c::S = c::make(); s.v }\n")]),
        ("lemma proof steps", &[("src/b.mkt", "pub fn id() -> u8 { 1 }\n"), ("src/b.proof.mkt", "pub lemma l() { assert c::one() == 1; }\n")]),
        ("implementation example", &[("src/b.mkt", "pub fn id() -> u8 { 1 }\nexample c::k() == 1;\n")]),
    ];
    for (what, files) in cases {
        let b = write(tmp.path(), "b", true, &["c"], files);
        accepted(&b, what);
    }
}

#[test]
fn a_strict_binary_exposes_the_public_items_of_its_modules() {
    let tmp = Dir::new("strict-binary");
    c(tmp.path());
    let files: &[(&str, &str)] = &[("src/main.mkt", "mod m;\nfn main() -> u8 { m::f(c::make()) }\n"), ("src/m.mkt", "pub fn f(s: c::S) -> u8 { s.v }\n")];
    let p = write(tmp.path(), "p", true, &["c"], files);
    let found = refused(&p, "K0009", "binary module");
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].0, "src/m.mkt");
    assert!(found[0].1.contains("`m::f`, in the public surface of `p`, exposes `c::S`"), "{}", found[0].1);
    write(tmp.path(), "p", true, &["c=public"], files);
    accepted(&p, "binary module with a public edge");
}

#[test]
fn a_strict_library_is_enforced_inside_a_legacy_consumer() {
    let tmp = Dir::new("legacy-consumer");
    // No public executable functions, so the default specification policy has nothing to ask.
    c_types(tmp.path());
    write(tmp.path(), "b", false, &["c"], &[("src/b.mkt", "pub const ONE: u8 = 1;\n")]);
    let l_impl: &[(&str, &str)] = &[("src/l.mkt", "pub const L: u8 = 3;\nfn helper() -> u8 { let s = c::S { v: b::ONE }; s.v }\n")];
    let l = write(tmp.path(), "l", true, &["b"], l_impl);
    let x = write(tmp.path(), "x", false, &["l"], &[("src/main.mkt", "fn main() -> u8 { l::L }\n")]);
    refused(&l, "K0008", "the library itself");
    // Every command that compiles the graph refuses before it proves, builds or runs anything.
    let commands: [&[&str]; 6] = [&["check"], &["run"], &["build"], &["test"], &["prove"], &["build", "--release", "--unreviewed"]];
    for command in commands {
        let run = kamotsu(&x, command);
        assert_eq!(run.code, 1, "{command:?}: {}", run.summary());
        assert_eq!(run.errors(), ["K0008"], "{command:?}: {}", run.summary());
        assert!(run.record("witness-cache").is_none(), "{command:?}: {}", run.summary());
        let d = run.messages.iter().find(|m| m["code"] == "K0008").unwrap();
        assert_eq!(d["location"]["file"], "dependencies/l/src/l.mkt");
        let message = d["message"].as_str().unwrap();
        assert!(message.contains("`c::S` is owned by package `c`, which `l` does not declare") && message.contains("l → b → c"), "{message}");
    }
    write(tmp.path(), "l", true, &["b", "c"], l_impl);
    let run = kamotsu(&x, &["check"]);
    assert_eq!(run.code, 0, "{}", run.summary());
    assert_eq!(kamotsu(&x, &["run"]).code, 3);
}

#[test]
fn strictness_and_visibility_are_validated_in_the_manifest() {
    let tmp = Dir::new("manifest");
    c(tmp.path());
    let b = write(tmp.path(), "b", false, &["c=public"], &[("src/b.mkt", "pub fn id() -> u8 { 1 }\n")]);
    let d = diagnostics(&b);
    assert_eq!(d.len(), 1, "{d:#?}");
    assert_eq!(d[0].0, "O0005");
    assert!(d[0].2.contains("strict_dependencies = true"), "{d:#?}");
    // The measurement validates the real manifests first: nothing can be measured.
    let run = kamotsu(&b, &["check", "--strict-dependencies"]);
    assert_eq!((run.code, run.errors()), (1, vec!["O0005".to_string()]), "{}", run.summary());
    let close = closing(&run);
    assert_eq!((close["packages_enumerated"].clone(), close["packages_measured"].clone()), (0.into(), 0.into()));
    assert!(close["packages_blocked"][0]["reason"].as_str().unwrap().contains("could not be discovered"));
    let b = write(tmp.path(), "b", true, &["c=open"], &[("src/b.mkt", "pub fn id() -> u8 { 1 }\n")]);
    let d = diagnostics(&b);
    assert_eq!(d.iter().map(|x| x.0.as_str()).collect::<Vec<_>>(), ["O0005"], "{d:#?}");
    assert!(d[0].2.contains("\"public\" or \"private\""), "{d:#?}");
    let manifest = b.join("Kamotsu.toml");
    let text = fs::read_to_string(&manifest).unwrap().replace("strict_dependencies = true", "strict_dependencies = \"yes\"").replace(", visibility = \"open\"", "");
    fs::write(&manifest, text).unwrap();
    let d = diagnostics(&b);
    assert_eq!(d.iter().map(|x| x.0.as_str()).collect::<Vec<_>>(), ["O0004"], "{d:#?}");
}

fn findings(run: &Run) -> Vec<&Value> {
    run.messages.iter().filter(|m| m["kind"] == "undeclared-reference" || m["kind"] == "private-exposure").collect()
}

fn closing(run: &Run) -> &Value {
    run.record("strict-dependencies").unwrap_or_else(|| panic!("no closing record: {}", run.summary()))
}

/// (kind, package, module, target, item, file, occurrences) of every finding, in order.
fn rows(run: &Run) -> Vec<String> {
    findings(run)
        .iter()
        .map(|f| {
            format!(
                "{} {} {} {} {} {} {}",
                f["kind"].as_str().unwrap(),
                f["package"].as_str().unwrap(),
                f["module"].as_str().unwrap(),
                f["target"].as_str().unwrap(),
                f["item"].as_str().unwrap(),
                f["location"]["file"].as_str().unwrap(),
                f["occurrences"]
            )
        })
        .collect()
}

#[test]
fn measurement_covers_a_graph_of_mixed_strictness() {
    let tmp = Dir::new("measure-mixed");
    c_types(tmp.path());
    write(tmp.path(), "b", true, &["c=public"], &[("src/b.mkt", "pub struct Bx { pub s: c::S }\n")]);
    write(tmp.path(), "e", false, &["c"], &[("src/e.mkt", "pub struct Ex { pub s: c::S }\n")]);
    let main = "fn main() -> u8 { let x = b::Bx { s: c::S { v: 1 } }; let y = e::Ex { s: c::S { v: x.s.v } }; y.s.v }\n";
    let a = write(tmp.path(), "a", false, &["b", "e"], &[("src/main.mkt", main)]);
    // Enforcement holds only `b` to R14, and `b` declares `c` public.
    let plain = kamotsu(&a, &["check"]);
    assert_eq!(plain.code, 0, "{}", plain.summary());

    let run = kamotsu(&a, &["check", "--strict-dependencies"]);
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(run.errors().is_empty(), "findings are records, not diagnostics: {}", run.summary());
    assert_eq!(
        rows(&run),
        ["undeclared-reference a main c c::S src/main.mkt 2", "private-exposure e e c c::S dependencies/e/src/e.mkt 1"]
    );
    let undeclared = findings(&run)[0];
    assert_eq!(undeclared["route"], serde_json::json!(["a", "b", "c"]));
    assert_eq!(undeclared["location"]["line"], 1);
    let exposure = findings(&run)[1];
    assert_eq!(exposure["declaration"], "e::Ex");
    assert_eq!(exposure["route"], serde_json::json!(["e::Ex", "c::S"]));
    let close = closing(&run);
    assert_eq!(close["packages_enumerated"], 4);
    assert_eq!(close["packages_measured"], 4);
    assert_eq!(close["packages_blocked"], serde_json::json!([]));
    assert_eq!(close["findings"], serde_json::json!({ "undeclared-reference": 1, "private-exposure": 1 }));
    assert_eq!(close["unexamined_proof_scripts"], serde_json::json!({ "a": 0, "b": 0, "c": 0, "e": 0 }));
    // The ordinary check of the root still ran.
    assert!(run.record("check").is_some(), "{}", run.summary());

    // Human output: the same findings in the same order, then the summary.
    let out = Command::new(env!("CARGO_BIN_EXE_kamotsu"))
        .arg("--package")
        .arg(&a)
        .args(["check", "--strict-dependencies"])
        .env("KAMOTSU_EVIDENCE_CACHE", common::shared_cache())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    let text = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = text.lines().collect();
    assert!(lines[0].starts_with("undeclared-reference: package `a`, module `main`, names `c::S` of package `c` at src/main.mkt:1:"), "{text}");
    assert!(lines[1].starts_with("private-exposure: package `e`, module `e`, exposes `c::S` in `e::Ex` of package `c`"), "{text}");
    assert!(lines[2].starts_with("strict dependencies: 4 packages enumerated, 4 measured, 0 not measured; 1 undeclared-reference and 1 private-exposure findings"), "{text}");
    assert!(lines[3].contains("stored proof scripts not examined, per package: a 0, b 0, c 0, e 0"), "{text}");
}

#[test]
fn measurement_counts_a_shared_package_once() {
    let tmp = Dir::new("measure-diamond");
    write(tmp.path(), "e", false, &[], &[("src/e.mkt", "pub struct T { pub v: u8 }\n")]);
    write(tmp.path(), "c", false, &["e"], &[("src/c.mkt", "pub fn get(t: e::T) -> u8 { t.v }\n")]);
    write(tmp.path(), "b", false, &["c"], &[("src/b.mkt", "pub fn f() -> u8 { 1 }\n")]);
    write(tmp.path(), "d", false, &["c"], &[("src/d.mkt", "pub fn g() -> u8 { 2 }\n")]);
    let a = write(tmp.path(), "a", false, &["b", "d"], &[("src/main.mkt", "fn main() -> u8 { if b::f() == 1 { d::g() } else { 0 } }\n")]);
    let run = kamotsu(&a, &["check", "--strict-dependencies"]);
    assert_eq!(run.code, 1, "{}", run.summary());
    assert_eq!(rows(&run), ["private-exposure c c e e::T dependencies/c/src/c.mkt 1"]);
    assert_eq!(closing(&run)["packages_measured"], 5);
}

#[test]
fn measurement_reports_every_failing_sibling() {
    let tmp = Dir::new("measure-siblings");
    c(tmp.path());
    let main = "fn main() -> u8 { if b::id() == 1 { d::id() } else { 0 } }\n";
    // Both siblings expose `c`.
    write(tmp.path(), "b", false, &["c"], &[("src/b.mkt", "pub fn id() -> u8 { 1 }\npub fn get(s: c::S) -> u8 { s.v }\n")]);
    write(tmp.path(), "d", false, &["c"], &[("src/d.mkt", "pub fn id() -> u8 { 1 }\npub fn get(s: c::S) -> u8 { s.v }\n")]);
    let a = write(tmp.path(), "a", false, &["b", "d"], &[("src/main.mkt", main)]);
    let run = kamotsu(&a, &["check", "--strict-dependencies"]);
    assert_eq!(run.code, 1, "{}", run.summary());
    assert_eq!(
        rows(&run),
        ["private-exposure b b c c::S dependencies/b/src/b.mkt 1", "private-exposure d d c c::S dependencies/d/src/d.mkt 1"]
    );
    // Both siblings fail their front end: both are reported, and the root cannot be measured.
    write(tmp.path(), "b", false, &["c"], &[("src/b.mkt", "pub fn id() -> u8 { true }\n")]);
    write(tmp.path(), "d", false, &["c"], &[("src/d.mkt", "pub fn id() -> u8 { true }\n")]);
    let run = kamotsu(&a, &["check", "--strict-dependencies"]);
    assert_eq!(run.code, 1, "{}", run.summary());
    let files: Vec<&str> = run.messages.iter().filter(|m| m["kind"] == "diagnostic").map(|m| m["location"]["file"].as_str().unwrap_or("")).collect();
    assert!(files.contains(&"src/b.mkt") && files.contains(&"src/d.mkt"), "{}", run.summary());
    assert!(findings(&run).is_empty());
    let close = closing(&run);
    assert_eq!(close["packages_measured"], 1);
    let blocked: Vec<&str> = close["packages_blocked"].as_array().unwrap().iter().map(|b| b["package"].as_str().unwrap()).collect();
    assert_eq!(blocked, ["b", "d", "a"]);
    assert!(close["packages_blocked"][2]["reason"].as_str().unwrap().contains("dependency `b`"));
    assert!(run.record("check").is_none());
}

#[test]
fn a_later_proof_failure_does_not_hide_the_findings() {
    let tmp = Dir::new("measure-proof");
    c_types(tmp.path());
    write(tmp.path(), "b", false, &["c"], &[("src/b.mkt", "pub const ONE: u8 = 1;\n")]);
    let main = "fn f() -> u8 ensures result == 2 { 1 }\nfn main() -> u8 { let s = c::S { v: b::ONE }; if s.v == 1 { f() } else { 0 } }\n";
    let a = write(tmp.path(), "a", false, &["b"], &[("src/main.mkt", main)]);
    let run = kamotsu(&a, &["check", "--strict-dependencies"]);
    assert_ne!(run.code, 0, "{}", run.summary());
    assert_eq!(rows(&run), ["undeclared-reference a main c c::S src/main.mkt 1"]);
    let closed = run.messages.iter().position(|m| m["kind"] == "strict-dependencies").unwrap();
    let failure = run.messages.iter().position(|m| m["kind"] == "diagnostic" && m["severity"] == "error");
    assert!(failure.is_some_and(|f| f > closed), "{}", run.summary());
    assert!(run.record("check").is_none());
}

#[test]
fn measurement_agrees_with_enforcement_when_every_package_opts_in() {
    let tmp = Dir::new("measure-agree");
    let graph = |strict: bool| {
        let base = tmp.path();
        write(base, "c", strict, &[], &[("src/c.mkt", C_IMPL), ("src/c.spec.mkt", C_SPEC)]);
        write(base, "b", strict, &["c"], &[("src/b.mkt", "use c::S;\npub fn make() -> S { c::make() }\npub fn other(s: c::S) -> u8 { s.v }\n")]);
        write(base, "a", strict, &["b"], &[("src/main.mkt", "use c::S;\nfn main() -> u8 { let s: c::S = b::make(); b::other(s) }\n")])
    };
    let key = |code: &str, l: &Value| format!("{code} {} {}:{}", l["file"].as_str().unwrap(), l["line"], l["column"]);
    let measured = |run: &Run| -> Vec<String> {
        let mut v: Vec<String> = findings(run)
            .iter()
            .map(|f| key(if f["kind"] == "undeclared-reference" { "K0008" } else { "K0009" }, &f["location"]))
            .collect();
        v.sort();
        v
    };
    let a = graph(false);
    let legacy = kamotsu(&a, &["check", "--strict-dependencies"]);
    assert_eq!(closing(&legacy)["findings"], serde_json::json!({ "undeclared-reference": 1, "private-exposure": 1 }), "{}", legacy.summary());
    let a = graph(true);
    let strict = kamotsu(&a, &["check", "--strict-dependencies"]);
    assert_eq!(rows(&strict), rows(&legacy));
    // Packages that opted in have findings, so the ordinary check is refused, as by `check`.
    assert_eq!(strict.code, 1);
    assert!(strict.record("check").is_none());
    assert!(strict.messages.iter().any(|m| m["kind"] == "status" && m["message"].as_str().unwrap().starts_with("check refused: `b`, `a` opted in")), "{}", strict.summary());
    let enforced = kamotsu(&a, &["check"]);
    assert_eq!(enforced.code, 1);
    let mut diagnosed: Vec<String> = enforced
        .messages
        .iter()
        .filter(|m| m["kind"] == "diagnostic")
        .map(|m| key(m["code"].as_str().unwrap(), &m["location"]))
        .collect();
    diagnosed.sort();
    assert_eq!(diagnosed, measured(&legacy), "{}", enforced.summary());
    // The import and the qualified type: two occurrences, one finding.
    let undeclared = findings(&legacy).into_iter().find(|f| f["kind"] == "undeclared-reference").unwrap();
    assert_eq!(undeclared["occurrences"], 2);
}

#[test]
fn check_accepts_only_the_measurement_flag_and_explain_knows_both_codes() {
    let tmp = Dir::new("flags");
    c(tmp.path());
    let run = kamotsu(&tmp.path().join("c"), &["check", "--strict"]);
    assert_eq!(run.code, 2);
    for code in ["K0008", "K0009"] {
        let run = kamotsu(tmp.path(), &["explain", code]);
        assert_eq!(run.code, 0, "{}", run.summary());
        assert!(run.record("explain").unwrap()["explanation"].as_str().unwrap().starts_with(code));
    }
}

/// Core, interface and inventory tree digests of four examples, as the base tree (before R14)
/// computed them in release builds.
const BASE: &[(&str, &str, &str, &[(&str, &str)])] = &[
    (
        "transfer",
        "sha256:127b9e2fabf33b4fd471863e6f8287998ce99796ec628f35faa44f8195776b04",
        "sha256:90aebd28380125310cb76daefb9671938ec697ff46057adaeaed7f0fc4c21994",
        &[("bank", "sha256:d7e21a6ce77bd9b8efebe22491be85f4a969cbd9cae69f7f237e2754b8bba5c1")],
    ),
    (
        "search",
        "sha256:042e05dec0ccd0ab3d3b488aad91693e60e206fc01dd09d1a7506b1e650d02bb",
        "sha256:190d24c7efbee2d7d2ed188a8ecc26deba9e47f5fa55ba02cbd757bfd103b78b",
        &[("search", "sha256:90f586dff86f58ebc572dc9605533b717b155e78a423ef116130cad792f7353f")],
    ),
    (
        "ledger",
        "sha256:e3be64a38f354d8a53da8ec4aef573bad1f461b641f4ae280072c4a220bad22c",
        "sha256:36a5d4628c321ff3b4b90054cdd2a164435813aca96b3b6d6c8b45a253c537c4",
        &[("ledger", "sha256:71faf2979658b300d8d7796f95e604373be89371501305724684c0f134924ecc")],
    ),
    (
        "codec",
        "sha256:cf2d7c6d95f0334413195cbc263fe16302907601093a459ea49ab981dffa5f14",
        "sha256:641d26da1264ea8b216b05a1927757b639b1ad3948adc6400968143d7590ffa4",
        &[
            ("codec", "sha256:79279af0e79d2c8aac4c2c86ed2efc7c3c3beddcc408ed33f37b401ba72b23b3"),
            ("wire", "sha256:834e0b3f87c49d6a05d51ae71c542d1ee1a931c9d88490fdb745e6c7eb2c1936"),
        ],
    ),
];

#[test]
fn packages_that_do_not_opt_in_compile_as_before() {
    for (example, core, tree, interfaces) in BASE {
        let pkg = kamotsu::load(&repo().join("examples").join(example)).unwrap_or_else(|e| panic!("{example}: {:?}", e.diagnostics));
        assert_eq!(pkg.program().digest().unwrap().to_string(), *core, "{example}: Core");
        assert_eq!(pkg.inventory.tree.to_string(), *tree, "{example}: inventory tree");
        let got: Vec<(String, String)> = pkg.interfaces.iter().map(|i| (i.module.clone(), i.digest.to_string())).collect();
        let want: Vec<(String, String)> = interfaces.iter().map(|(m, d)| (m.to_string(), d.to_string())).collect();
        assert_eq!(got, want, "{example}: interfaces");
    }
}
