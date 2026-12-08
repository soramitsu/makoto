//! A projected call may discard arithmetic for other result lanes. Other calls
//! still use the ordinary function, including those reached on alternate paths.
mod common;

use makoto_cgen::{emit_library, Mode};
use makoto_front::{check_package, Options};
use std::{fs, process::Command};

const SOURCE: &str = r#"
fn mix(x: u32) -> u32 {
    let a = (x *% 739) ^ (x >> 7);
    let b = (a +% 167) *% (a ^ 303);
    (b >> 3) ^ ((b +% x) *% 109)
}
pub fn pair(x: u32) -> [u32; 2] { [mix(x), mix(x +% 17)] }
pub fn left(x: u32) -> u32 { let one = pair(x); let two = one; two[0] }
pub fn right(x: u32) -> u32 { let one = pair(x); one[1] }
pub fn both(x: u32) -> u32 { let one = pair(x); one[0] ^ one[1] }
pub fn dynamic(x: u32, at: usize) -> u32 { let one = pair(x); one[at] }
pub fn escape(x: u32) -> [u32; 2] { pair(x) }
pub fn choose(x: u32, first: bool) -> u32 {
    let one = pair(x);
    if first { one[0] } else { one[1] }
}
fn main() {}
"#;

fn emit(src: &str, mode: Mode) -> String {
    let opts = Options {
        package: "lanes".into(),
        granted: None,
    };
    let prog = check_package(&[("src/main.mkt", src.as_bytes())], &opts)
        .unwrap()
        .program;
    emit_library(&prog, mode, &["main".into()].into_iter().collect(), false).unwrap()
}

const BODY: &str = "mk_project_fn";

#[test]
fn only_profitable_single_lane_uses_select_the_inline_body() {
    let c = emit(SOURCE, Mode::Release);
    // One prototype, one actual body, the ordinary wrapper and two direct calls.
    assert_eq!(c.matches(BODY).count(), 5);
    assert_eq!(
        c.lines().filter(|l| l.contains(" = mk_project_fn")).count(),
        2
    );
    assert!(!emit(SOURCE, Mode::Checked).contains(BODY));

    for (old, new) in [
        (
            "[mix(x), mix(x +% 17)]",
            "let shared = mix(x); [shared, shared]",
        ),
        ("[mix(x), mix(x +% 17)]", "[x +% 1, x +% 2]"),
        (
            "[mix(x), mix(x +% 17)]",
            "if x == 0 { [0, 1] } else { [mix(x), mix(x +% 17)] }",
        ),
        ("pub fn pair", "#[inline(always)] pub fn pair"),
    ] {
        let src = SOURCE.replace(old, new);
        assert!(!emit(&src, Mode::Release).contains(BODY), "{new}");
    }
    let extra = (0..3)
        .map(|n| format!("fn extra{n}(x: u32) -> u32 {{ let a = pair(x); a[0] }}\n"))
        .collect::<String>();
    assert!(!emit(&(SOURCE.to_owned() + &extra), Mode::Release).contains(BODY));
}

#[test]
fn c_abi_agrees_on_single_and_full_results() {
    let dir = common::Dir::new("projected-array");
    let path = dir.path().join("unit.c");
    let exe = dir.path().join("run");
    let c = emit(SOURCE, Mode::Release);
    assert!(c.contains(BODY));
    fs::write(
        &path,
        c + r#"
static uint32_t mix(uint32_t x) {
    uint32_t a = (x * 739u) ^ (x >> 7);
    uint32_t b = (a + 167u) * (a ^ 303u);
    return (b >> 3) ^ ((b + x) * 109u);
}
int main(void) {
    uint32_t x = 0xffffffffu;
    for (unsigned i = 0; i < 300; ++i) {
        uint32_t a = mix(x), b = mix(x + 17u);
        mk_a2_uint32_t all = makoto_5lanes_4main_pair(x), copy = makoto_5lanes_4main_escape(x);
        if (all.data[0] != a || all.data[1] != b || copy.data[0] != a || copy.data[1] != b
            || makoto_5lanes_4main_left(x) != a || makoto_5lanes_4main_right(x) != b
            || makoto_5lanes_4main_both(x) != (a ^ b)
            || makoto_5lanes_4main_choose(x, 0) != b || makoto_5lanes_4main_choose(x, 1) != a
            || makoto_5lanes_4main_dynamic(x, i) != ((i & 1) ? b : a)) return 1;
        x = x * 1664525u + 1013904223u;
    }
    return 0;
}
"#,
    )
    .unwrap();
    let cc = Command::new("cc")
        .args(["-O3", "-std=c11", "-Wall", "-Werror"])
        .arg(&path)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    assert!(Command::new(exe).status().unwrap().success());
}
