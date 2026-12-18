//! Compare optimized mask expressions against independent word-level identities.
#[path = "behavior/native.rs"]
mod native;

use makoto_cgen::{emit_c_for_target, target::Target, Mode};
use makoto_front::{check_linked_package_as, LanguageProfile, Options};
use std::fmt::Write;

fn compare(profile: LanguageProfile, source: &str, expected: &str) {
    let program = check_linked_package_as(
        profile,
        &[("src/main.mkt", source.as_bytes())],
        &Options {
            package: "masks".into(),
            granted: None,
        },
        &[],
    )
    .unwrap()
    .program;
    for (mode, target) in [
        (Mode::Checked, Target::Portable),
        (Mode::Release, Target::Portable),
        (Mode::Release, Target::Arm64),
        (Mode::Release, Target::Metal),
    ] {
        let c = emit_c_for_target(&program, mode, target).unwrap();
        for sanitize in [false, true] {
            let result = native::compile_and_run(&c, sanitize);
            assert!(
                result.status.success() && result.stderr.is_empty(),
                "{mode:?}, {target:?}, sanitized {sanitize}: {}",
                String::from_utf8_lossy(&result.stderr)
            );
            assert_eq!(String::from_utf8(result.stdout).unwrap(), expected);
        }
    }
}

#[test]
fn signed_masks_preserve_live_values_across_assignment() {
    // The two occurrences of a & y straddle a write to a. Reusing the
    // first result for the second would change the output.
    let source = r#"
        fn masks(x: i8, y: i8, z: i8) -> i8 {
            let mut a = x;
            let prior = a & y;
            let expanded = prior ^ (a & z) ^ (prior & z);
            a = !z;
            let current = a & y;
            let inverted = (!current | current) ^ current;
            (expanded >> 1) ^ inverted
        }
        fn main() uses io {
            let mut i = 0usize;
            while i < 256 decreases 256 - i {
                let x = i as% i8;
                let y = (i *% 73) as% i8;
                let z = (i +% 37) as% i8;
                print_int(masks(x, y, z) as i64);
                println();
                i += 1;
            }
        }
    "#;
    let mut expected = String::new();
    for i in 0..=u8::MAX {
        let x = i as i8;
        let y = x.wrapping_mul(73);
        let z = x.wrapping_add(37);
        writeln!(expected, "{}", ((x & (y | z)) >> 1) ^ !(!z & y)).unwrap();
    }
    compare(LanguageProfile::V0_1, source, &expected);
}

#[test]
fn wide_mask_products_and_all_ones_use_both_halves() {
    let source = r#"
        fn product(c: u128, d: u128, e: u128, f: u128) -> u128 {
            let v = (c & e) ^ ((c & f) ^ (d & (e ^ f)));
            let ones = v | !v;
            let zero = e ^ e;
            (v | zero) ^ (ones >> 1)
        }
        fn pick(mask: u128, x: u128, y: u128) -> u128 {
            (mask & x) ^ (!mask & y)
        }
        fn main() uses io {
            let mut i = 0usize;
            while i < 128 decreases 128 - i {
                let x = 1u128 <<% (i as u32);
                let y = product(x, 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbu128,
                                !x, 0x33333333333333334444444444444444u128);
                print_uint((y >> 64) as% u64);
                println();
                print_uint(y as% u64);
                println();
                let choice = pick(x, !y, y);
                print_uint((choice >> 64) as% u64);
                println();
                print_uint(choice as% u64);
                println();
                i += 1;
            }
        }
    "#;
    let mut expected = String::new();
    for i in 0..128 {
        let x = 1u128 << i;
        let d = 0xaaaa_aaaa_aaaa_aaaa_bbbb_bbbb_bbbb_bbbbu128;
        let f = 0x3333_3333_3333_3333_4444_4444_4444_4444u128;
        let y = ((x ^ d) & (!x ^ f)) ^ (u128::MAX >> 1);
        writeln!(expected, "{}\n{}", y >> 64, y as u64).unwrap();
        let choice = y ^ x;
        writeln!(expected, "{}\n{}", choice >> 64, choice as u64).unwrap();
    }
    compare(LanguageProfile::V0_2, source, &expected);
}

#[test]
fn random_signed_masks_across_six_inputs_window_resets_and_writes() {
    // Use the same stream of words at four signed widths. Each output is
    // compared separately so two bad transformations cannot cancel out.
    let mut source = String::from(
        r#"
        fn step(s: u64) -> u64 {
            let x = s ^ (s <<% 13);
            let y = x ^ (x >> 7);
            y ^ (y <<% 17)
        }
        "#,
    );
    let mut calls = String::new();
    let widths = [8, 16, 32, 64];
    for width in widths {
        let ty = format!("i{width}");
        let chain = " ^ b".repeat(30);
        writeln!(
            source,
            r#"
            fn check_{ty}(x:{ty}, b:{ty}, c:{ty}, d:{ty}, e:{ty}, f:{ty}, g:{ty}) uses io {{
                let mut a = x;
                let five = (a & b & (c ^ d)) ^ (a & b & e);
                print_int(five as i64);
                println();
                let six = ((a | b) & (c ^ d) & e) ^ ((a | b) & (c ^ d) & f);
                print_int(six as i64);
                println();
                print_int(((b & a) | (c & !a)) as i64);
                println();
                print_int((!((a & b) ^ (a & c)) ^ !(b & c)) as i64);
                println();
                print_int((!a & !b & !c) as i64);
                println();
                print_int((!a & !b & !c & !d & !e & !f) as i64);
                println();
                print_int((a ^ b ^ c ^ d ^ e ^ f) as i64);
                println();
                let seven = (a ^ b ^ c ^ d ^ e ^ f ^ g) ^ b ^ c ^ d ^ e ^ f;
                print_int(seven as i64);
                println();
                let before = a{chain};
                let after = before ^ b;
                print_int(after as i64);
                println();
                let prior = (a & b & (c ^ d)) ^ (a & b & e);
                a = !f;
                let updated = (a & b & (c ^ d)) ^ (a & b & e);
                print_int((prior ^ updated) as i64);
                println();
            }}
        "#
        )
        .unwrap();
        writeln!(
            calls,
            "check_{ty}(a as% {ty}, b as% {ty}, c as% {ty}, d as% {ty}, \
             e as% {ty}, f as% {ty}, g as% {ty});"
        )
        .unwrap();
    }
    writeln!(
        source,
        r#"
        fn main() uses io {{
            let mut s = 0x123456789abcdef0u64;
            let mut i = 0usize;
            while i < 256 decreases 256 - i {{
                let a = step(s);
                let b = step(a);
                let c = step(b);
                let d = step(c);
                let e = step(d);
                let f = step(e);
                let g = step(f);
                s = g;
                {calls}
                i += 1;
            }}
        }}
    "#
    )
    .unwrap();
    let mut seed = 0x1234_5678_9abc_def0u64;
    let mut expected = String::new();
    for _ in 0..256 {
        let words: [u64; 7] = std::array::from_fn(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        });
        for width in widths {
            let shift = 64 - width;
            let [a, b, c, d, e, f, g] = words.map(|w| ((w << shift) as i64) >> shift);
            for value in [
                a & b & (c ^ d ^ e),
                (a | b) & (c ^ d) & (e ^ f),
                (a & b) | (!a & c),
                (a & b) | (b & c) | (a & c),
                !(a | b | c),
                !(a | b | c | d | e | f),
                a ^ b ^ c ^ d ^ e ^ f,
                a ^ g,
                a ^ b,
                (a ^ !f) & b & (c ^ d ^ e),
            ] {
                writeln!(expected, "{value}").unwrap();
            }
        }
    }
    compare(LanguageProfile::V0_1, &source, &expected);
}
