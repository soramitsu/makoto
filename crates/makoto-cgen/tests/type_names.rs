//! Generated C type names never meet a prelude name, whatever the number of types.
//!
//! Regression: the struct with Core type id 128 is `mk_s128` in C (`layout.rs`), and the
//! 128-bit prelude declared `typedef __int128 mk_s128`, so clang refused every unit that
//! had that struct and a 128-bit integer (C0712 from `build` and `test --native`), while
//! `check` passed. Whether it happened depended only on how many types a program and its
//! dependencies declare.
#[path = "behavior/native.rs"]
mod native;

use makoto_cgen::{emit_c, emit_library_pair, Mode};
use std::collections::{BTreeMap, BTreeSet};

/// `n` one-field structs and as many unit enums, each used, plus a `u128` sum so the
/// 128-bit prelude is emitted. Struct `S{k}` and enum `E{k}` are declared in that order.
fn source(n: usize) -> String {
    let mut s = String::new();
    for k in 0..n {
        s.push_str(&format!("struct S{k} {{ a: u8 }}\nenum E{k} {{ A, B }}\n"));
    }
    s.push_str("pub fn total() -> u128 {\n    let mut t: u128 = 0;\n");
    for k in 0..n {
        s.push_str(&format!(
            "    let s{k}: S{k} = S{k} {{ a: {} }};\n    t = t + (s{k}.a as u128);\n    let e{k}: E{k} = E{k}::B;\n    match e{k} {{ E{k}::A => {{}}, E{k}::B => {{ t = t + 1; }} }}\n",
            k % 7
        ));
    }
    s.push_str("    t\n}\n\nfn main() uses io {\n    let t: u128 = total();\n    if t < 100000 {\n        print_uint(t as u64);\n        println();\n    }\n}\n");
    s
}

fn program(n: usize) -> makoto_core::Program {
    let text = source(n);
    let options = makoto_front::Options { package: "type_names".into(), granted: None };
    makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2,
        &[("src/main.mkt", text.as_bytes())],
        &options,
        &[],
    )
    .unwrap_or_else(|e| panic!("{e:?}"))
    .program
}

/// Every `typedef … NAME;` of a unit, with its count.
fn typedef_names(c: &str) -> BTreeMap<String, usize> {
    let mut names = BTreeMap::new();
    for line in c.lines().filter(|l| l.starts_with("typedef ")) {
        if let Some(name) = line
            .trim_end_matches(';')
            .rsplit(|ch: char| !(ch.is_ascii_alphanumeric() || ch == '_'))
            .find(|w| !w.is_empty())
        {
            *names.entry(name.to_owned()).or_insert(0) += 1;
        }
    }
    names
}

#[test]
fn a_struct_with_type_id_128_builds_next_to_a_wide_integer() {
    let n = 140;
    let p = program(n);
    let struct_ids: Vec<usize> = p
        .types
        .iter()
        .enumerate()
        .filter(|(_, t)| matches!(t, makoto_core::TypeDef::Struct(_)))
        .map(|(i, _)| i)
        .collect();
    assert!(struct_ids.contains(&128), "type 128 must be a struct for this test: {struct_ids:?}");
    // Each struct contributes 0..=6 and each enum 1.
    let expected: u64 = (0..n as u64).map(|k| k % 7 + 1).sum();
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit_c(&p, mode).unwrap_or_else(|e| panic!("{e:?}"));
        assert!(c.contains("typedef unsigned __int128 mk_u128;"), "the prelude must be present");
        assert!(c.contains("mk_s128"), "struct 128 must be emitted");
        let twice: Vec<_> = typedef_names(&c).into_iter().filter(|(_, k)| *k > 1).collect();
        assert!(twice.is_empty(), "{mode:?}: typedef names declared twice: {twice:?}");
        for sanitize in [false, true] {
            let out = native::compile_and_run(&c, sanitize);
            assert!(out.status.success(), "{mode:?} sanitize={sanitize}: {}", String::from_utf8_lossy(&out.stderr));
            assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected.to_string());
        }
    }
    // The library header qualifies the same names (`makoto_<package>_s128`).
    let modules = BTreeSet::from(["main".to_owned()]);
    let (unit, header) = emit_library_pair(&p, Mode::Release, &modules).unwrap_or_else(|e| panic!("{e:?}"));
    for text in [&unit, &header] {
        let twice: Vec<_> = typedef_names(text).into_iter().filter(|(_, k)| *k > 1).collect();
        assert!(twice.is_empty(), "library: typedef names declared twice: {twice:?}");
    }
}
