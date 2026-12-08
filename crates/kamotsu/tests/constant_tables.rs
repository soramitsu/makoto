//! Storage, escape, bulk-copy and fault behavior of shared literal numeric arrays.
mod common;

use makoto_cgen::{emit_library, Mode};
use makoto_front::{check_package, Options};
use std::{fs, process::Command};

const VALUES: &str = "[11, 22, 33, 44, 55, 66, 77, 88]";
const SOURCE: &str = r#"
const LUT: [u32; 8] = [11, 22, 33, 44, 55, 66, 77, 88];
pub fn first(i: usize) -> u32 { let words = LUT; words[i] }
pub fn again(i: usize) -> u32 { let other = LUT; other[i] }
pub fn copy(out: &mut [u32; 8], end: usize) {
    let words = LUT;
    let mut i = 0usize;
    while i < end invariant i <= end decreases end - i {
        out[i] = words[i];
        i += 1;
    }
}
fn main() {}
"#;

fn emit(source: &str, mode: Mode) -> String {
    let options = Options {
        package: "tbl".into(),
        granted: None,
    };
    let p = check_package(&[("src/main.mkt", source.as_bytes())], &options)
        .unwrap()
        .program;
    emit_library(&p, mode, &["main".into()].into_iter().collect(), false).unwrap()
}

const DECL: &str = "static const mk_a8_uint32_t mk_table";

#[test]
fn equal_tables_share_storage_only_at_equal_types_and_values() {
    let suffix = r#"
fn different(i: usize) -> u32 { let other: [u32; 8] = [11,22,33,44,55,66,77,89]; other[i] }
fn signed(i: usize) -> i32 { let other: [i32; 8] = [11,22,33,44,55,66,77,88]; other[i] }
"#;
    for mode in [Mode::Release, Mode::Checked] {
        assert_eq!(emit(SOURCE, mode).matches(DECL).count(), 1);
        let c = emit(&(SOURCE.to_owned() + suffix), mode);
        // i32 and u32 share a C storage type, but their Makoto keys differ.
        assert_eq!(c.matches(DECL).count(), 3);
        assert_eq!(c, emit(&(SOURCE.to_owned() + suffix), mode));
    }
}

#[test]
fn whole_array_uses_mutation_and_nonliteral_initializers_keep_owned_slots() {
    for source in [
        format!("fn get(i: usize) -> u32 {{ let mut x: [u32; 8] = {VALUES}; x[0] = 123; x[i] }}"),
        format!("fn get(i: usize, a: u32) -> u32 {{ let x = [a,22,33,44,55,66,77,88]; x[i] }}"),
        format!("fn read(x: &[u32; 8]) -> u32 {{ x[0] }} fn get(i: usize) -> u32 {{ let x: [u32; 8] = {VALUES}; x[i] +% read(&x) }}"),
        format!("fn get(i: usize) -> [u32; 8] {{ let x: [u32; 8] = {VALUES}; let unused = x[i]; x }}"),
        "fn get(i: usize) -> u32 { let x: [u32; 2] = [1,2]; x[i] }".into(),
    ] {
        let unit = source + "\nfn main() {}";
        assert!(!emit(&unit, Mode::Release).contains("mk_table"), "{unit}");
    }
}

#[test]
fn native_pool_preserves_checked_fault_and_release_indexing() {
    let dir = common::Dir::new("constant-table");
    let path = dir.path().join("tables.c");
    let exe = dir.path().join("tables");
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit(SOURCE, mode);
        assert!(c.contains(DECL));
        assert!(c.contains("mk_bulk_copy32("));
        fs::write(
            &path,
            c + r#"
int main(int argc, char **argv) {
    (void)argv;
    mk_a8_uint32_t out = {0};
    makoto_3tbl_4main_copy(&out, 8);
    for (uint64_t i = 0; i < 8; i++) {
        uint32_t want = (uint32_t)(11 * (i + 1));
        if (out.data[i] != want || makoto_3tbl_4main_first(i) != want ||
            makoto_3tbl_4main_again(i) != want) return 1;
    }
    if (argc > 1 && makoto_3tbl_4main_first(9) != 22) return 2;
    return 0;
}
"#,
        )
        .unwrap();
        let build = Command::new("cc")
            .args(["-O3", "-std=c11", "-Wall", "-Werror"])
            .arg(&path)
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        assert!(Command::new(&exe).status().unwrap().success());
        let bad = Command::new(&exe).arg("bounds").output().unwrap();
        if mode == Mode::Checked {
            assert_eq!(bad.status.code(), Some(101));
            let record = String::from_utf8_lossy(&bad.stderr);
            assert!(record.contains("main::first#s1.bounds.1"), "{record}");
        } else {
            assert!(bad.status.success());
        }
    }
}
