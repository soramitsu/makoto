//! `kamotsu new <name>` creates a binary starter with a private entry point.
//! The starter can rehearse release and verification with `--unreviewed`.
//! A signed release requires a public function with a sealed specification.

use super::{Ctx, FAILURE, SUCCESS};
use crate::codes;
use makoto_base::{Diagnostic, SourceMap, Span};

pub fn manifest(name: &str) -> String {
    format!(
        "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n[toolchain]\nmakoto = \"{}\"\nproof_profile = \"{}\"\n\n[verification]\nmemory_safety = \"required\"\narithmetic_safety = \"required\"\nfunctional_correctness = \"required\"\nconcurrency_safety = \"required\"\nverified_dependencies = true\nverified_codegen = false\nallow_unproven_assumptions = false\n\n[capabilities]\nio = true\n",
        crate::identity::MAKOTO_VERSION, crate::native_proof::PROFILE
    )
}

pub const MAIN: &str = "fn main()\n    uses io\n{\n    print_str(\"hello, world\");\n    println();\n}\n";

pub fn run(ctx: &Ctx, name: &str) -> i32 {
    let r = ctx.reporter;
    let map = SourceMap::new();
    if !ofuda::names::is_package_name(name) {
        r.diagnostic(&Diagnostic::error(codes::NEW, Span::DUMMY, format!("`{name}` is not a package name (an ASCII letter, then letters, digits, `_` or `-`)")), &map);
        return FAILURE;
    }
    let dir = ctx.root.join(name);
    if std::fs::symlink_metadata(&dir).is_ok() {
        r.diagnostic(&Diagnostic::error(codes::NEW, Span::DUMMY, format!("`{}` already exists", dir.display())), &map);
        return FAILURE;
    }
    let res = std::fs::create_dir_all(dir.join("src"))
        .and_then(|_| std::fs::write(dir.join("Kamotsu.toml"), manifest(name)))
        .and_then(|_| std::fs::write(dir.join("src/main.mkt"), MAIN));
    if let Err(e) = res {
        r.diagnostic(&Diagnostic::error(codes::IO, Span::DUMMY, format!("cannot create the package: {e}")), &map);
        return FAILURE;
    }
    r.status("Kamotsu", format!("created binary package `{name}` in {}", dir.display()));
    SUCCESS
}
