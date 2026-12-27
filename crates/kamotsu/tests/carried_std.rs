//! D-207 in the shape the fi_models lane hit (W4): a library that grants `alloc` names
//! `std::string::utf8_span` in its specification, and a dependency that grants nothing and
//! uses no `std` is checked with the graph's one `std`, which then holds `std::string`.
//! Before D-207 the dependency was charged for `String::try_clone`, `try_from` and
//! `try_push_str` (three `E0701`, reported at std's `src/string.mkt`); now a package is
//! charged only for the `std` functions it reaches. A dependency that does reach an
//! allocating `std` function still needs the grant.

mod common;
use common::{kamotsu_without_lean, Dir};
use std::{fs, path::Path};

fn package(base: &Path, name: &str, extra: &str, source: &str, spec: &str) {
    let dir = base.join(name);
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(
        dir.join("Kamotsu.toml"),
        format!(
            "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"\n[verification]\nmemory_safety = \"required\"\narithmetic_safety = \"required\"\nfunctional_correctness = \"required\"\nconcurrency_safety = \"required\"\n[library]\nmodules = [\"{name}\"]\n{extra}"
        ),
    )
    .unwrap();
    fs::write(dir.join(format!("src/{name}.mkt")), source).unwrap();
    fs::write(dir.join(format!("src/{name}.spec.mkt")), spec).unwrap();
}

const PLAIN_SPEC: &str = "pub fn seven() -> u8\n    ensures result == 7;\n\nexample seven() == 7;\nexample seven() != 6;\n";

#[test]
fn a_dependency_is_not_charged_for_a_std_module_only_its_dependant_names() {
    let d = Dir::new("carried-std");
    package(d.path(), "plain", "", "pub fn seven() -> u8 {\n    7\n}\n", PLAIN_SPEC);
    package(
        d.path(),
        "wire",
        "[capabilities]\nalloc = true\n[dependencies]\nplain = { path = \"../plain\" }\n",
        "pub fn one() -> u8 {\n    1\n}\n",
        "use std::string::utf8_span;\n\npub fn one() -> u8\n    ensures utf8_span(Seq::empty(), 0, 0) ==> result == 1;\n\nexample one() == 1;\nexample one() != 2;\n",
    );
    let checked = kamotsu_without_lean(&d.path().join("wire"), &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
    assert!(!checked.has_error("E0701"), "{}", checked.summary());

    // The control: `plain` reaches `String::try_from` without a grant and is refused for its
    // own function.
    let reaching = "use std::string::String;\n\npub fn seven() -> u8 {\n    match String::try_from(\"x\") { Ok(s) => 7, Err(e) => 7 }\n}\n";
    let spec = PLAIN_SPEC.replace("-> u8\n    ensures", "-> u8\n    uses alloc\n    ensures");
    package(d.path(), "plain", "", reaching, &spec);
    let refused = kamotsu_without_lean(&d.path().join("wire"), &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(refused.messages_of("E0701").iter().any(|m| m.contains("`plain::seven` uses `alloc`")), "{}", refused.summary());
}

/// The probe of the coordinator and the fi_store lane (a root granting everything, with
/// `prost` and `chrono` as dependencies), for each carried `std` module whose functions
/// declare effects: one dependency imports the module and grants its effects, the other
/// grants nothing and imports nothing. Before D-207 the second was charged for the
/// module's functions: `std::string` (alloc: `String::try_clone`, `try_from`,
/// `try_push_str`), `std::collections` (alloc: its own four and, through its import,
/// `std::string`'s three), `std::env` (env and alloc: `snapshot`) and `std::net` (net:
/// `connect`, `TcpStream::recv`, `close`). `std::cmp` declares no effects.
#[test]
fn a_sibling_without_grants_is_not_charged_for_any_carried_module() {
    for module in ["string", "collections", "env", "net"] {
        let d = Dir::new("carried-std-sibling");
        package(d.path(), "plain", "", "pub fn seven() -> u8 {\n    7\n}\n", PLAIN_SPEC);
        let dep = format!("dep_{module}");
        package(
            d.path(),
            &dep,
            "[capabilities]\nalloc = true\nenv = true\nnet = true\n",
            &format!("use std::{module};\n\npub fn one() -> u8 {{\n    1\n}}\n"),
            "pub fn one() -> u8\n    ensures result == 1;\n\nexample one() == 1;\nexample one() != 2;\n",
        );
        let root = d.path().join("root");
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(
            root.join("Kamotsu.toml"),
            format!(
                "[package]\nname = \"root\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"\n[verification]\nmemory_safety = \"required\"\narithmetic_safety = \"required\"\nfunctional_correctness = \"required\"\nconcurrency_safety = \"required\"\n[capabilities]\nio = true\nalloc = true\nenv = true\nnet = true\nrand = true\ntime = true\nthread = true\n[dependencies]\n{dep} = {{ path = \"../{dep}\" }}\nplain = {{ path = \"../plain\" }}\n"
            ),
        )
        .unwrap();
        fs::write(root.join("src/main.mkt"), "fn main() -> u8 {\n    0\n}\n").unwrap();
        let checked = kamotsu_without_lean(&root, &["check"]);
        assert_eq!(checked.code, 0, "std::{module}: {}", checked.summary());
        assert!(!checked.has_error("E0701"), "std::{module}: {}", checked.summary());
    }
}

#[test]
fn writing_a_file_needs_fs_but_not_the_allocator_used_by_read() {
    let d = Dir::new("carried-fs");
    package(d.path(), "plain", "", "pub fn seven() -> u8 { 7 }\n", PLAIN_SPEC);
    // The writer reaches only write_new. Loading fs also brings in bytes
    // through read, but neither the writer nor plain should need alloc.
    let writer = d.path().join("writer");
    let dependencies = "[dependencies]\nplain = { path = \"../plain\" }\n";
    let source = "use std::fs::write_new;\nuse std::path;\n\n\
                  pub fn save() -> Result<(), i64> { write_new(b\"out\", b\"x\") }\n";
    let spec = "pub fn save() -> Result<(), i64> uses fs\n\
                ensures match result { Ok(_) => true, Err(e) => -4095 <= e && e < 0 };\n\
                example save() admits Ok(());\nexample save() forbids Err(0);\n";
    let granted = format!("[capabilities]\nfs = true\n{dependencies}");
    package(d.path(), "writer", &granted, source, spec);
    kamotsu::load(&writer).unwrap_or_else(|e| panic!("{:?}", e.diagnostics));

    package(d.path(), "writer", dependencies, source, spec);
    let refused = kamotsu_without_lean(&writer, &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(refused.messages_of("E0701").iter().any(|m| m.contains("`writer::save` uses `fs`")), "{}", refused.summary());
}
