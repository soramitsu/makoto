//! Exercise generated C with runtime operands and Rust's independent word arithmetic.
use super::*;
use std::fmt::Write;
use std::fs;
use std::process::Command;

fn vector(bytes: &mut Vec<u8>, a: u128, b: u128) {
    let (x, y) = (a as i128, b as i128);
    let (q, r) = if y == 0 {
        (0, 0)
    } else {
        (x.wrapping_div(y), x.wrapping_rem(y))
    };
    for value in [
        a,
        b,
        a.checked_div(b).unwrap_or(0),
        a.checked_rem(b).unwrap_or(0),
        q as u128,
        r as u128,
        u128::from(b == 0),
        u128::from(x.checked_div(y).is_none()),
    ] {
        bytes.extend(value.to_ne_bytes());
    }
}

#[test]
fn wide_division_and_remainder_match_rust() {
    let mut bytes = Vec::new();
    for k in 0..128 {
        let bit = 1u128 << k;
        for d in [bit - 1, bit, bit + 1, bit.wrapping_neg()] {
            for n in [0, 1, 1 << 64, 1 << 127, d, d.wrapping_mul(2), u128::MAX] {
                vector(&mut bytes, n, d);
            }
        }
    }
    // Include wide numerators with both narrow and wide, nontrivial denominators.
    let mut seed = 0x63a5_53bf_7828_f0d3_u128;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for k in 0..4096 {
        vector(&mut bytes, next(), next() >> (k % 128));
    }

    let mut checks = String::new();
    for (i, ty) in [IntTy::U128, IntTy::I128].into_iter().enumerate() {
        for (j, op) in [BinOp::Div, BinOp::Rem].into_iter().enumerate() {
            let expr = binary(op, ty, "v[0]", "v[1]");
            assert_eq!(expr.faults[0].0, "div_zero");
            writeln!(
                checks,
                "if ({} != v[{}] || (mk_u128){} != v[{}]) return {};",
                expr.value,
                2 + 2 * i + j,
                expr.faults[0].1,
                6 + i,
                10 + 2 * i + j
            )
            .unwrap();
        }
    }
    let source = format!(
        r#"#include <stdio.h>
#include <stdint.h>
{PRELUDE}
{}
int main(void) {{
    FILE *in = fopen("cases", "rb");
    if (!in) return 1;
    mk_u128 v[8];
    for (unsigned i = 0; i < {}; ++i) {{
        if (fread(v, sizeof v, 1, in) != 1) return 2;
        {checks}
    }}
    return fclose(in);
}}
"#,
        helpers(&checks),
        bytes.len() / (8 * 16)
    );
    let dir = std::env::temp_dir().join(format!("makoto-div128-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    struct Cleanup(std::path::PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let _cleanup = Cleanup(dir.clone());
    fs::write(dir.join("cases"), bytes).unwrap();
    fs::write(dir.join("division.c"), source).unwrap();
    #[cfg(windows)]
    let (mut cc, exe) = {
        let mut clang = Command::new(r"C:\Program Files\LLVM\bin\clang.exe");
        clang.args(["-fuse-ld=lld", "-D_CRT_SECURE_NO_WARNINGS"]);
        (clang, "division.exe")
    };
    #[cfg(not(windows))]
    let (mut cc, exe) = (Command::new("/usr/bin/cc"), "division");
    let status = cc
        .current_dir(&dir)
        .args([
            "-std=c11",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "division.c",
            "-o",
            exe,
        ])
        .status()
        .unwrap();
    assert!(status.success());
    let run = Command::new(dir.join(exe))
        .current_dir(&dir)
        .status()
        .unwrap();
    assert!(run.success(), "wide division model mismatch: {run}");
}
