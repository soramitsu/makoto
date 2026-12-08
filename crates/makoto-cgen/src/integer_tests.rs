//! Each case is run with runtime operands so integer promotions, shifts, and overflow
//! cannot hide behind C constant folding. The model uses mathematical i128 operands
//! and u128 for the one product that may exceed i128.
use super::*;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::process::{Command, Stdio};

#[derive(Clone, Copy, Debug)]
enum Operator {
    Binary(BinOp),
    Neg,
    BitNot,
    Cast(IntTy, bool),
}

fn operators(ty: IntTy) -> Vec<Operator> {
    use BinOp::*;
    let mut ops = vec![
        Add, Sub, Mul, AddWrap, SubWrap, MulWrap, Div, Rem, Shl, ShlWrap, Shr, BitAnd, BitOr,
        BitXor, Eq, Ne, Lt, Le, Gt, Ge,
    ]
    .into_iter()
    .map(Operator::Binary)
    .collect::<Vec<_>>();
    if ty.signed() {
        ops.push(Operator::Neg);
    }
    ops.push(Operator::BitNot);
    for to in IntTy::ALL {
        ops.push(Operator::Cast(to, false));
        ops.push(Operator::Cast(to, true));
    }
    ops
}

fn encoded(ty: IntTy, value: i128) -> u64 {
    value.rem_euclid(1i128 << ty.bits()) as u64
}

fn model(ty: IntTy, op: Operator, a: i128, b: i128) -> Result<u64, &'static str> {
    let checked = |x: i128| {
        if ty.contains(x) {
            Ok(encoded(ty, x))
        } else {
            Err("overflow")
        }
    };
    let op = match op {
        Operator::Binary(op) => op,
        Operator::Neg => return checked(-a),
        Operator::BitNot => return Ok(encoded(ty, !a)),
        Operator::Cast(to, wrapping) => {
            return if wrapping || to.contains(a) {
                Ok(encoded(to, a))
            } else {
                Err("overflow")
            }
        }
    };
    if op.is_shift() && b >= i128::from(ty.bits()) {
        return Err("shift");
    }
    use BinOp::*;
    match op {
        Add => checked(a + b),
        Sub => checked(a - b),
        Mul => checked(a.checked_mul(b).ok_or("overflow")?),
        AddWrap => Ok(encoded(ty, a + b)),
        SubWrap => Ok(encoded(ty, a - b)),
        MulWrap => {
            let product = u128::from(encoded(ty, a)) * u128::from(encoded(ty, b));
            Ok((product % (1u128 << ty.bits())) as u64)
        }
        Div | Rem if b == 0 || (ty.signed() && a == ty.min() && b == -1) => Err("div_zero"),
        Div => Ok(encoded(ty, a / b)),
        Rem => Ok(encoded(ty, a % b)),
        Shl => checked(a * (1i128 << b)),
        ShlWrap => Ok(encoded(ty, a * (1i128 << b))),
        Shr => Ok(encoded(ty, a >> b)),
        BitAnd => Ok(encoded(ty, a & b)),
        BitOr => Ok(encoded(ty, a | b)),
        BitXor => Ok(encoded(ty, a ^ b)),
        Eq => Ok(u64::from(a == b)),
        Ne => Ok(u64::from(a != b)),
        Lt => Ok(u64::from(a < b)),
        Le => Ok(u64::from(a <= b)),
        Gt => Ok(u64::from(a > b)),
        Ge => Ok(u64::from(a >= b)),
    }
}

fn boundary_values(ty: IntTy) -> BTreeSet<i128> {
    let mut values = BTreeSet::new();
    for v in [
        ty.min(),
        ty.max(),
        ty.min() / 2,
        ty.max() / 2,
        -7,
        -3,
        -1,
        0,
        1,
        3,
        7,
        1 << (ty.bits() / 2),
        -(1 << (ty.bits() / 2)),
        0xaaaa,
        0x5555,
    ] {
        values.extend([v - 1, v, v + 1].into_iter().filter(|x| ty.contains(*x)));
    }
    values
}

fn inputs(ty: IntTy, op: Operator) -> Vec<(i128, i128)> {
    let mut lhs = boundary_values(ty);
    let rhs = match op {
        Operator::Cast(to, _) => {
            for v in [to.min(), to.max()] {
                lhs.extend([v - 1, v, v + 1].into_iter().filter(|x| ty.contains(*x)));
            }
            vec![0]
        }
        Operator::Neg | Operator::BitNot => vec![0],
        Operator::Binary(op) if op.is_shift() => {
            let w = i128::from(ty.bits());
            let counts = [0, 1, w / 2, w - 1, w, w + 1, i128::from(u32::MAX)];
            for count in counts.iter().copied().filter(|n| *n < w) {
                for edge in [ty.min() >> count, ty.max() >> count] {
                    lhs.extend(
                        [edge - 1, edge, edge + 1]
                            .into_iter()
                            .filter(|x| ty.contains(*x)),
                    );
                }
            }
            counts.to_vec()
        }
        Operator::Binary(_) => lhs.iter().copied().collect(),
    };
    lhs.into_iter()
        .flat_map(|a| rhs.iter().map(move |b| (a, *b)))
        .collect()
}

fn fault_number(class: &str) -> i32 {
    match class {
        "overflow" => 1,
        "div_zero" => 2,
        "shift" => 3,
        other => panic!("unexpected fault class {other}"),
    }
}

fn generated_case(ty: IntTy, op: Operator, id: usize) -> String {
    let rhs_width = if matches!(op, Operator::Binary(b) if b.is_shift()) {
        32
    } else {
        ty.bits()
    };
    // Use the actual Core carrier widths to exercise the C usual arithmetic conversions.
    let lhs = format!("(uint{}_t)a", ty.bits());
    let rhs = format!("(uint{rhs_width}_t)b");
    let expression = match op {
        Operator::Binary(op) => binary(op, ty, &lhs, &rhs),
        Operator::Neg => neg(ty, &lhs),
        Operator::BitNot => bit_not(ty, &lhs),
        Operator::Cast(to, wrapping) => cast(ty, to, wrapping, &lhs),
    };
    let mut case = format!("case {id}: got = {};\n", expression.value);
    for (index, (class, predicate)) in expression.faults.into_iter().enumerate() {
        if index > 0 {
            case.push_str("else ");
        }
        writeln!(case, "if ({predicate}) fault = {};", fault_number(class)).unwrap();
    }
    case.push_str("break;\n");
    case
}

#[test]
#[cfg_attr(
    windows,
    ignore = "requires the optional Windows Clang ASan and UBSan runtimes"
)]
fn words_execute_against_model_under_sanitizers() {
    execute_words_against_model(true);
}

#[cfg(windows)]
#[test]
fn words_execute_against_model_on_windows() {
    execute_words_against_model(false);
}

fn execute_words_against_model(sanitize: bool) {
    let mut cases = String::new();
    let mut vectors = String::new();
    let mut descriptions = Vec::new();
    for ty in IntTy::ALL {
        for op in operators(ty) {
            let id = descriptions.len();
            descriptions.push((ty, op));
            cases.push_str(&generated_case(ty, op, id));
            for (a, b) in inputs(ty, op) {
                let (fault, value) = match model(ty, op, a, b) {
                    Ok(v) => (0, v),
                    Err(class) => (fault_number(class), 0),
                };
                let lhs = encoded(ty, a);
                let rhs = if matches!(op, Operator::Binary(b) if b.is_shift()) {
                    b as u64
                } else {
                    encoded(ty, b)
                };
                writeln!(vectors, "{id} {lhs:x} {rhs:x} {fault} {value:x}").unwrap();
            }
        }
    }
    let main_body = format!(
        r#"
int main(void) {{
    unsigned id;
    int expected_fault;
    uint64_t a, b, expected;
    int count;
    while ((count = scanf("%u %" SCNx64 " %" SCNx64 " %d %" SCNx64,
                           &id, &a, &b, &expected_fault, &expected)) == 5) {{
        volatile uint64_t got;
        int fault = 0;
        switch (id) {{
            {cases}
            default: return 2;
        }}
        if (fault != expected_fault || (fault == 0 && got != expected)) {{
            fprintf(stderr, "%u %" PRIx64 " %" PRIx64 " expected=%d:%" PRIx64
                    " got=%d:%" PRIx64 "\n", id, a, b, expected_fault, expected, fault, got);
            return 1;
        }}
    }}
    return count == EOF && !ferror(stdin) ? 0 : 2;
}}
"#
    );
    let source = format!(
        "#include <inttypes.h>\n#include <stdio.h>\n{}\n{main_body}",
        prelude(&main_body),
    );
    let mode = if sanitize { "sanitized" } else { "optimized" };
    let dir = std::env::temp_dir().join(format!("makoto-cgen-words-{}-{mode}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    struct Cleanup(std::path::PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let _cleanup = Cleanup(dir.clone());
    fs::write(dir.join("words.c"), source).unwrap();
    fs::write(dir.join("cases"), vectors).unwrap();
    #[cfg(windows)]
    let (mut compiler, executable) = {
        let mut clang = Command::new(r"C:\Program Files\LLVM\bin\clang.exe");
        clang
            .arg(format!(
                "--target={}-pc-windows-msvc",
                std::env::consts::ARCH
            ))
            .args(["-fuse-ld=lld", "-D_CRT_SECURE_NO_WARNINGS"]);
        (clang, "words.exe")
    };
    #[cfg(not(windows))]
    let (mut compiler, executable) = (Command::new("/usr/bin/cc"), "words");
    if sanitize {
        compiler.args(["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]);
    }
    let compile = compiler
        .args([
            "-std=c11",
            "-O2",
            // Keep the sanitizer sensitive to an accidental signed operation after a
            // narrow unsigned carrier undergoes C's integer promotions.
            "-fno-wrapv",
            "-fno-strict-aliasing",
            "-Wall",
            "-Wextra",
            "-Werror",
            "words.c",
            "-o",
            executable,
        ])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        compile.status.success(),
        "{}",
        String::from_utf8_lossy(&compile.stderr)
    );
    let run = Command::new(dir.join(executable))
        .current_dir(&dir)
        .stdin(Stdio::from(fs::File::open(dir.join("cases")).unwrap()))
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&run.stderr);
    let failed_op = stderr
        .split_whitespace()
        .next()
        .and_then(|id| id.parse::<usize>().ok())
        .and_then(|id| descriptions.get(id));
    assert!(
        run.status.success() && stderr.is_empty(),
        "{failed_op:?}: {stderr}"
    );
}

#[test]
fn literals_use_unsigned_bits_and_reject_out_of_range() {
    for ty in IntTy::ALL {
        for value in boundary_values(ty) {
            assert_eq!(
                literal(ty, &value.to_string()),
                Some(format!("UINT64_C({})", encoded(ty, value)))
            );
        }
        assert_eq!(literal(ty, &(ty.min() - 1).to_string()), None);
        assert_eq!(literal(ty, &(ty.max() + 1).to_string()), None);
        assert_eq!(literal(ty, "123); exit(1)"), None);
    }
}
