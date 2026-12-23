//! Compile the definitions as a downstream crate would, with no C dependency.
use super::program;
use crate::{emit_library_bundle, target::Target, Mode};
use std::{fs, process::Command};

const PREFIX: &str = "makoto_x10_6367656e2d7465737473_4main_";

#[test]
fn only_unconditional_supported_release_exports_have_rust_definitions() {
    let p = program(
        r#"
        pub fn leaf(x: u64) -> u64 { x +% 1 }
        pub fn guarded(x: u64) -> u64 requires x > 0 { x - 1 }
        pub fn caller(x: u64) -> u64 {
            if x > 0 { return leaf(x); }
            0
        }
        pub fn unsupported(xs: &[u32]) -> usize { words(&xs) }
        pub fn words(xs: &[u32]) -> usize { xs.len() }
        fn private_leaf(x: u64) -> u64 { x }
        fn main() {}
        "#,
    );
    let modules = ["main".into()].into();
    let emit = |mode, modules| emit_library_bundle(&p, mode, modules, Target::Portable).unwrap();
    let checked = emit(Mode::Checked, &modules);
    assert!(checked.rust_inline.is_empty());
    let release = emit(Mode::Release, &modules);
    assert_eq!(release.header, checked.header);
    for name in ["leaf", "guarded", "caller", "words"] {
        assert!(release.header.contains(&format!("{PREFIX}{name}(")));
    }
    assert_eq!(release.rust_inline.len(), 2);
    assert!(release.rust_inline.contains_key(&format!("{PREFIX}leaf")));
    assert!(release.rust_inline.contains_key(&format!("{PREFIX}caller")));
    assert!(emit(Mode::Release, &["hidden".into()].into())
        .rust_inline
        .is_empty());
}

const LEAVES: &str = r#"
fn store(x: u64, dst: &mut u64) -> bool {
    dst = x;
    true
}

pub fn decimal(text: &[u8], coefficient: &mut u64, scale: &mut i64) -> bool {
    let mut at = 0usize;
    let mut n = 0u64;
    let mut places = 0i64;
    let mut point = false;
    while at < text.len() decreases text.len() - at {
        let b = text[at];
        if b >= 48 && b <= 57 {
            n = n *% 10 +% ((b - 48) as u64);
            if point { places += 1; }
        } else if b == 46 && !point {
            point = true;
        } else {
            return false;
        }
        at += 1;
    }
    scale = -places;
    store(n, &mut coefficient)
}

pub fn mix(x: i64, y: i64, flip: bool) -> i64 {
    let bits = (x as% u64) -% (y as% u64);
    let rotated = (bits <<% 13) | (bits >> 51);
    let r = x % 7;
    let mask = if flip { -r } else { r };
    (rotated as% i64) ^ ((x / 7) & !mask)
}
"#;

const RANK: &str = r#"
pub fn rank(x: &[u8], y: &[u8]) -> u8 {
    let mut at = 0usize;
    while at < x.len() && at < y.len() decreases x.len() - at {
        if x[at] < y[at] { return 0; }
        if x[at] > y[at] { return 2; }
        at += 1;
    }
    if at < x.len() { return 2; }
    if at < y.len() { return 0; }
    1
}
"#;

// Independent Rust oracles exercise both the specialized slice comparison and
// ordinary Core control flow. Include a nonstandard tie to distinguish the two.
const DRIVER: &str = r#"
fn check_decimal(text: &[u8]) {
    let mut digits = text.split(|&b| b == b'.');
    let whole = digits.next().unwrap();
    let fraction = digits.next().unwrap_or_default();
    let valid = digits.next().is_none() && whole.iter().chain(fraction).all(u8::is_ascii_digit);
    let (mut value, mut scale) = (123, 456);
    assert_eq!(decimal(text, &mut value, &mut scale), valid, "{text:?}");
    let expected = if valid {
        let n = whole.iter().chain(fraction).fold(0u64, |acc, &b| {
            acc.wrapping_mul(10).wrapping_add(u64::from(b - b'0'))
        });
        (n, -(fraction.len() as i64))
    } else {
        (123, 456)
    };
    assert_eq!((value, scale), expected, "{text:?}");
}

fn main() {
    for x in [i128::MIN, -11, 0, 7, i128::MAX] {
        assert_eq!(quotient((x >> 64) as u64, x as u64), x / 10);
    }
    let samples: &[&[u8]] = &[
        b"", b".", b".7", b"1.", b"1.2.3", b"12.034", b"18446744073709551616",
        b"127", b"127\0", &[0], &[127], &[128], &[255], &[255, 0],
    ];
    for &x in samples {
        check_decimal(x);
        for &y in samples {
            let want = if x < y { 0 } else if x > y { 2 } else { 1 };
            assert_eq!(rank(x, y), want);
            assert_eq!(near(x, y), if x == y { 7 } else { want });
        }
    }
    for byte in 0..=u8::MAX {
        check_decimal(&[b'9', byte, b'0']);
        check_decimal(&[b'.', b'1', byte]);
    }
    let words = [i64::MIN, -17, -1, 0, 1, 23, i64::MAX];
    for x in words {
        for y in words {
            for flip in [true, false] {
                let mask = (x % 7) * if flip { -1 } else { 1 };
                let want = x.wrapping_sub(y).rotate_left(13) ^ ((x / 7) & !mask);
                assert_eq!(mix(x, y, flip), want);
            }
        }
    }
}
"#;

#[test]
fn optimized_inline_rust_matches_scalar_and_slice_oracles() {
    let near = RANK
        .replace("fn rank", "fn near")
        .replace("    1\n", "    7\n");
    let p = program(&format!("{LEAVES}{RANK}{near}fn main() {{}}"));
    let bundle =
        emit_library_bundle(&p, Mode::Release, &["main".into()].into(), Target::Portable).unwrap();
    let mut source = String::new();
    for name in ["decimal", "mix", "rank", "near"] {
        let symbol = format!("{PREFIX}{name}");
        let definition = &bundle.rust_inline[&symbol];
        // Other results only skip the common prefix, which orders two ranges.
        assert_eq!(definition.contains("v0.cmp(v1)"), name == "rank", "{definition}");
        source.push_str(definition);
        source.push_str(&format!("\nuse {symbol} as {name};\n"));
    }
    let wide = makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2,
        &[(
            "src/main.mkt",
            br#"
            fn divide(x: i128, divisor: i128) -> i128 requires divisor > 0 { x / divisor }
            pub fn quotient(hi: u64, lo: u64) -> i128 {
                let x = ((hi as% i128) <<% 64) | (lo as% i128);
                let table: [i128; 2] = [5, 10]; divide(x, table[1])
            }
            fn main() {}
        "#,
        )],
        &makoto_front::Options {
            package: "cgen-tests".into(),
            granted: None,
        },
        &[],
    )
    .unwrap()
    .program;
    let bundle = emit_library_bundle(
        &wide,
        Mode::Release,
        &["main".into()].into(),
        Target::Portable,
    )
    .unwrap();
    let symbol = format!("{PREFIX}quotient");
    source.push_str(&bundle.rust_inline[&symbol]);
    source.push_str(&format!("\nuse {symbol} as quotient;\n"));
    source.push_str(DRIVER);
    run("oracles", &source);
}

pub(super) fn run(case: &str, source: &str) {
    let dir =
        std::env::temp_dir().join(format!("makoto-cgen-inline-{case}-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let binary = dir.join(format!("driver{}", std::env::consts::EXE_SUFFIX));
    fs::write(dir.join("driver.rs"), source).unwrap();
    let compiled = Command::new("rustc")
        .current_dir(&dir)
        .args(["--edition=2021", "-O", "--deny", "warnings", "driver.rs"])
        .output()
        .unwrap();
    let result = if compiled.status.success() {
        Command::new(binary).current_dir(&dir).output().unwrap()
    } else {
        compiled
    };
    fs::remove_dir_all(dir).unwrap();
    assert!(
        result.status.success(),
        "{}\n{source}",
        String::from_utf8_lossy(&result.stderr)
    );
}
