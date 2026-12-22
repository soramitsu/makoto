//! `BigInt` and `BigUint` have one meaning in the interpreter, generated C, constant
//! evaluation and executable contracts. `num-bigint` computes the expected values here. The
//! interpreter also uses it, but the native runtime (`makoto-cgen/src/bigint.h`) does not.
mod common;
#[allow(dead_code)]
mod services_common;

use makoto_cgen::{emit_c, Mode};
use makoto_core::Program;
use makoto_interp::{FaultClass, Interpreter, Outcome};
use num_bigint::{BigInt, Sign};
use std::fmt::Write as _;
use std::fs;
use std::process::{Command, Output};

const BITS: [u32; 6] = [128, 256, 512, 1024, 4096, 16384];

fn check(source: &str) -> Result<Program, String> {
    makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2,
        &[("src/main.mkt", source.as_bytes())],
        &makoto_front::Options { package: "big".into(), granted: None },
        &[],
    )
    .map(|checked| checked.program)
    .map_err(|e| e.iter().map(|d| format!("{} {}", d.code, d.message)).collect::<Vec<_>>().join("\n"))
}

fn native(program: &Program, mode: Mode, flags: &[&str], main: &str) -> Output {
    let dir = common::Dir::new("bigint");
    let unit = emit_c(program, mode).unwrap();
    let source = if main.is_empty() { unit } else { format!("#define main package_main\n{unit}\n#undef main\n{main}") };
    fs::write(dir.path().join("unit.c"), source).unwrap();
    let built = Command::new("cc")
        .current_dir(dir.path())
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .args(flags)
        .args(["unit.c", "-o", "unit"])
        .output()
        .unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    Command::new(dir.path().join("unit")).output().unwrap()
}

/// Deterministic operands: a fixed xorshift stream.
struct Numbers(u64);

impl Numbers {
    fn word(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x9e37_79b9_7f4a_7c15)
    }

    /// Exactly `bits` bits.
    fn magnitude(&mut self, bits: u32) -> BigInt {
        let bytes: Vec<u8> = (0..bits.div_ceil(64)).flat_map(|_| self.word().to_le_bytes()).collect();
        let low = BigInt::from_bytes_le(Sign::Plus, &bytes) % (BigInt::from(1) << (bits - 1));
        (BigInt::from(1) << (bits - 1)) + low
    }
}

#[test]
fn every_evaluator_agrees_at_every_magnitude() {
    std::thread::scope(|scope| {
        for bits in BITS {
            scope.spawn(move || agree(bits));
        }
    });
}

fn agree(bits: u32) {
    let mut numbers = Numbers(u64::from(bits) | 1);
    let power = |k: u32| BigInt::from(1) << k;
    let values = [
        BigInt::from(0),
        BigInt::from(-1),
        BigInt::from(1),
        power(bits),
        power(bits) - 1,
        -power(bits),
        -power(bits) - 1,
        numbers.magnitude(bits),
        -numbers.magnitude(bits),
        numbers.magnitude(bits / 2),
        -numbers.magnitude(bits / 2 + 1),
    ];
    let counts = [0, 1, 63, 64, 65, bits - 1, bits, bits + 1];
    let zero = BigInt::from(0);
    // The run-time order of the output, then the same values as package constants.
    let mut expected = String::new();
    let mut constants = String::new();
    let mut prints = String::new();
    let mut constant = |text: String, value: &BigInt| {
        let k = prints.lines().count();
        writeln!(constants, "const R{k}: BigInt = {text};").unwrap();
        writeln!(prints, "show(R{k});").unwrap();
        value.to_string()
    };
    let mut folded = String::new();
    for (i, a) in values.iter().enumerate() {
        let shown: Vec<(String, BigInt)> = values
            .iter()
            .enumerate()
            .flat_map(|(j, b)| {
                let mut row = vec![("+", a + b), ("-", a - b), ("*", a * b), ("&", a & b), ("|", a | b), ("^", a ^ b)];
                if *b != zero {
                    row.extend([("/", a / b), ("%", a % b)]);
                }
                row.into_iter().map(move |(op, v)| (format!("V{i} {op} V{j}"), v))
            })
            .chain(counts.iter().flat_map(|k| [(format!("V{i} << {k}"), a << k), (format!("V{i} >> {k}"), a >> k)]))
            .chain([(format!("!V{i}"), !a), (format!("-V{i}"), -a)])
            .collect();
        for (k, (text, value)) in shown.iter().enumerate() {
            writeln!(expected, "{value}").unwrap();
            // Every operator, and a rotating choice of operands.
            if (k + i) % 9 == 0 {
                writeln!(folded, "{}", constant(text.clone(), value)).unwrap();
            }
        }
        let order: String = values.iter().map(|b| format!("{}{}{}", u8::from(a < b), u8::from(a == b), u8::from(a <= b))).collect();
        writeln!(expected, "{order}").unwrap();
    }
    let literals: String = values.iter().enumerate().map(|(i, v)| format!("const V{i}: BigInt = {v};\n")).collect();
    let list = |n: usize| (0..n).map(|i| format!("V{i}")).collect::<Vec<_>>().join(", ");
    let source = format!(
        "{literals}{constants}
        fn show(x: BigInt) uses io {{ print_bigint(x); println(); }}
        fn bit(b: bool) uses io {{ print_uint(if b {{ 1 }} else {{ 0 }}); }}
        fn add(x: BigInt, y: BigInt) -> BigInt ensures result == x + y {{ x + y }}
        fn sub(x: BigInt, y: BigInt) -> BigInt ensures result == x - y {{ x - y }}
        fn mul(x: BigInt, y: BigInt) -> BigInt ensures result == x * y {{ x * y }}
        fn and(x: BigInt, y: BigInt) -> BigInt ensures result == x & y {{ x & y }}
        fn or(x: BigInt, y: BigInt) -> BigInt ensures result == x | y {{ x | y }}
        fn xor(x: BigInt, y: BigInt) -> BigInt ensures result == x ^ y {{ x ^ y }}
        fn shl(x: BigInt, k: u32) -> BigInt ensures result == x << k {{ x << k }}
        fn shr(x: BigInt, k: u32) -> BigInt ensures result == x >> k {{ x >> k }}
        fn not(x: BigInt) -> BigInt ensures result == !x {{ !x }}
        fn negate(x: BigInt) -> BigInt ensures result == -x {{ -x }}
        fn quotient(x: BigInt, y: BigInt) -> BigInt requires y != 0
            ensures result * y + (x - result * y) == x
            ensures x >= 0 && y > 0 ==> result == x / y {{ x / y }}
        fn rest(x: BigInt, y: BigInt) -> BigInt requires y != 0
            ensures x >= 0 && y > 0 ==> result == x % y {{ x % y }}
        fn main() uses io {{
            let v = [{}];
            let counts = [{}];
            for i in 0..v.len() {{
                for j in 0..v.len() {{
                    show(add(v[i], v[j])); show(sub(v[i], v[j])); show(mul(v[i], v[j]));
                    show(and(v[i], v[j])); show(or(v[i], v[j])); show(xor(v[i], v[j]));
                    if v[j] != 0 {{ show(quotient(v[i], v[j])); show(rest(v[i], v[j])); }}
                }}
                for j in 0..counts.len() {{ show(shl(v[i], counts[j])); show(shr(v[i], counts[j])); }}
                show(not(v[i]));
                show(negate(v[i]));
                for j in 0..v.len() {{ bit(v[i] < v[j]); bit(v[i] == v[j]); bit(v[i] <= v[j]); }}
                println();
            }}
            {prints}
        }}",
        list(values.len()),
        counts.map(|k| format!("{k}u32")).join(", "),
    );
    expected.push_str(&folded);
    let program = check(&source).unwrap_or_else(|e| panic!("{bits} bits: {e}"));
    let mut out = Vec::new();
    let entry = Interpreter::new(&program).unwrap().run_entry(&mut out).unwrap();
    assert!(entry.run.contracts_ok() && entry.run.unknown.is_empty(), "{bits} bits: executable contracts");
    assert_eq!(first_difference(&out, &expected), None, "{bits} bits: interpreter");
    let variants: [(Mode, &[&str]); 3] = [
        (Mode::Release, &["-O2"]),
        (Mode::Checked, &["-O2"]),
        (Mode::Checked, &["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]),
    ];
    for (mode, flags) in variants {
        let run = native(&program, mode, flags, "");
        assert!(run.status.success() && run.stderr.is_empty(), "{bits} bits: {}", String::from_utf8_lossy(&run.stderr));
        assert_eq!(first_difference(&run.stdout, &expected), None, "{bits} bits: native {mode:?} {flags:?}");
    }
}

/// The first unequal line, shortened: the values have thousands of digits.
fn first_difference(actual: &[u8], expected: &str) -> Option<(usize, String, String)> {
    let actual = String::from_utf8_lossy(actual);
    let short = |s: Option<&str>| s.map_or("<end>".to_owned(), |s| s.chars().take(60).collect());
    let (mut a, mut e) = (actual.lines(), expected.lines());
    for line in 0.. {
        match (a.next(), e.next()) {
            (None, None) => return None,
            (x, y) if x != y => return Some((line, short(x), short(y))),
            _ => {}
        }
    }
    unreachable!()
}

#[test]
fn undefined_operations_fault_in_every_evaluator() {
    let far = BigInt::from(1) << 16384u32;
    let mut cases = vec![
        ("0BigUint - 1BigUint".to_owned(), FaultClass::Overflow),
        (format!("{far}BigUint - {}BigUint", &far + 1), FaultClass::Overflow),
        ("(-1BigInt) as BigUint".to_owned(), FaultClass::Overflow),
        (format!("({}BigInt) as BigUint", -&far), FaultClass::Overflow),
        (format!("{far}BigInt / 0BigInt"), FaultClass::DivZero),
        (format!("{far}BigUint % 0BigUint"), FaultClass::DivZero),
    ];
    let mut defined = Vec::new();
    for bits in [8u32, 16, 32, 64, 128] {
        let one = BigInt::from(1);
        let (signed, unsigned): (BigInt, BigInt) = (&one << (bits - 1), &one << bits);
        for (ty, low, high) in [("i", -&signed, &signed - 1), ("u", BigInt::from(0), &unsigned - 1)] {
            for out in [&low - 1, &high + 1, far.clone(), -&far] {
                cases.push((format!("({out}BigInt) as {ty}{bits}"), FaultClass::Overflow));
            }
            for inside in [&low, &high] {
                defined.push(format!("(({inside}BigInt) as {ty}{bits}) as BigInt == {inside}"));
            }
        }
    }
    let program = check(&format!("fn main() uses io {{ {} }}", defined.iter().map(|d| format!("print_bool({d});")).collect::<String>())).unwrap();
    let mut out = Vec::new();
    Interpreter::new(&program).unwrap().run_entry(&mut out).unwrap();
    assert_eq!(String::from_utf8_lossy(&out), "true".repeat(defined.len()));
    assert_eq!(native(&program, Mode::Checked, &["-O1"], "").stdout, out);

    // One program per class of fault keeps the compiler runs few: the case is chosen by the
    // first input byte.
    let arms: String = cases.iter().enumerate().map(|(k, (e, _))| format!("{k} => {{ let x = {e}; }}\n")).collect();
    let program = check(&format!(
        "fn main() uses io {{ match read_byte() {{ Some(b) => match b {{ {arms} _ => {{}} }}, None => {{}} }} }}"
    ))
    .unwrap();
    let dir = common::Dir::new("bigint-faults");
    fs::write(dir.path().join("unit.c"), emit_c(&program, Mode::Checked).unwrap()).unwrap();
    assert!(Command::new("cc").current_dir(dir.path()).args(["-std=c11", "-O1", "unit.c", "-o", "unit"]).status().unwrap().success());
    for (k, (text, class)) in cases.iter().enumerate() {
        let input = dir.path().join("input");
        fs::write(&input, [k as u8]).unwrap();
        let run = Command::new(dir.path().join("unit")).stdin(fs::File::open(&input).unwrap()).output().unwrap();
        let status = match class {
            FaultClass::DivZero => 103,
            _ => 102,
        };
        assert_eq!(run.status.code(), Some(status), "{text}");
        let entry = Interpreter::new(&program).unwrap().run_entry_with_io(&mut [k as u8].as_slice(), &mut Vec::new()).unwrap();
        let Outcome::Fault(fault) = &entry.run.outcome else { panic!("{text}: no interpreter fault") };
        assert_eq!(fault.class, *class, "{text}");
        let ty = match text.rsplit_once(" as ") {
            Some((_, ty)) => ty,
            None if text.contains("BigUint") => "BigUint",
            None => "BigInt",
        };
        let refused = check(&format!("const C: {ty} = {text}; fn main() {{}}"));
        assert!(refused.is_err(), "{text} has no constant value");
    }
}

/// Values are reclaimed while a long computation runs, not when its entry returns.
#[test]
fn a_long_loop_keeps_a_constant_working_set() {
    let program = check(
        "fn main() uses io {
            let step = (1BigInt << 2048) + 1;
            let mut x: BigInt = 0;
            for i in 0u32..2000000 { x = x + step; if i % 2 == 0 { x -= step; } }
            print_bool(x == step * 1000000);
        }",
    )
    .unwrap();
    let main = r#"
#include <sys/resource.h>
int main(void) {
    int status = package_main();
    struct rusage usage;
    getrusage(RUSAGE_SELF, &usage);
#if defined(__APPLE__)
    long kib = usage.ru_maxrss / 1024;
#else
    long kib = usage.ru_maxrss;
#endif
    fprintf(stderr, "%ld", kib);
    return status;
}"#;
    let run = native(&program, Mode::Release, &["-O2"], main);
    assert_eq!(run.stdout, b"true");
    // Two million sums of 264 bytes would retain more than 500 MiB.
    let kib: u64 = String::from_utf8_lossy(&run.stderr).parse().unwrap();
    assert!(kib < 32 * 1024, "peak resident set {kib} KiB");
}

const PACKAGE: &str = "[package]\nname = \"bits\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n\
    [toolchain]\nmakoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"\n\n[library]\nmodules = [\"bits\"]\n";

const CONTRACTS: &str = "
pub fn low(x: BigInt) -> BigInt ensures 0 <= result && result < 256 { x & 0xff }
pub fn floor(x: BigInt) -> BigInt ensures result * 1024 <= x && x < result * 1024 + 1024 { x >> 10 }
pub fn flip(x: BigInt) -> BigInt ensures result == -x - 1 { !x }
pub fn scale(x: BigUint) -> BigUint ensures result == x * 1606938044258990275541962092341162602522202993782792835301376 { x << 200 }
pub fn grow(x: BigUint, k: u32) -> BigUint ensures result >= x { x << k }
pub fn shrink(x: BigInt, k: u32) -> BigInt ensures x < 0 ==> x <= result && result < 0 { x >> k }
pub fn join(a: BigUint, b: BigUint) -> BigUint ensures a <= result && result <= a + b { a | b }
pub fn meet(a: BigUint, b: BigUint) -> BigUint ensures result <= a && result <= b { a & b }
pub fn differ(a: BigUint, b: BigUint) -> BigUint ensures result == a ^ b && result <= a + b { a ^ b }
";

fn open_goals(source: &str) -> (Vec<String>, usize) {
    let dir = common::Dir::new("bigint-contracts");
    fs::create_dir(dir.path().join("src")).unwrap();
    fs::write(dir.path().join("Kamotsu.toml"), PACKAGE).unwrap();
    fs::write(dir.path().join("src/bits.mkt"), source).unwrap();
    let run = common::kamotsu_without_lean(dir.path(), &["proof-coverage", "--report", "report.json"]);
    let report = fs::read(dir.path().join("report.json")).unwrap_or_else(|_| panic!("{}", run.summary()));
    let report: serde_json::Value = serde_json::from_slice(&report).unwrap();
    let goals = report["obligations"].as_array().unwrap();
    let open = goals.iter().filter(|g| g["replayed"] != true).map(|g| g["id"].as_str().unwrap().to_owned()).collect();
    (open, goals.len())
}

#[test]
fn bitwise_contracts_replay_natively() {
    let (open, goals) = open_goals(CONTRACTS);
    assert_eq!(open, Vec::<String>::new());
    assert!(goals >= 9, "{goals}");
}

/// Each edit makes one postcondition false for some integers. A sampled check could miss it.
#[test]
fn false_bitwise_contracts_stay_open() {
    let edits = [
        ("result < 256", "result < 255", "low"),
        ("x < result * 1024 + 1024", "x < result * 1024 + 1023", "floor"),
        ("result == -x - 1", "result == -x", "flip"),
        ("{ x << 200 }", "{ x << 201 }", "scale"),
        ("ensures result >= x", "ensures result > x", "grow"),
        ("x < 0 ==> x <= result", "x <= result", "shrink"),
        ("result <= a + b { a | b }", "result < a + b { a | b }", "join"),
        ("result <= a && result <= b { a & b }", "result <= a && result < b { a & b }", "meet"),
        ("result == a ^ b && result <= a + b { a ^ b }", "result == a | b && result <= a + b { a ^ b }", "differ"),
    ];
    std::thread::scope(|scope| {
        for (from, to, function) in edits {
            scope.spawn(move || {
                assert_eq!(CONTRACTS.matches(from).count(), 1, "{from}");
                let (open, _) = open_goals(&CONTRACTS.replace(from, to));
                assert!(!open.is_empty() && open.iter().all(|g| g.starts_with(&format!("bits::{function}#"))), "{function}: {open:?}");
            });
        }
    });
}

/// Eight tasks read one shared vector and update one total under its lock.
#[test]
fn threaded_programs_release_verify_and_rebuild() {
    let fixture = common::repo().join("crates/kamotsu/tests/fixtures/bigint/threads");
    let start = BigInt::parse_bytes(b"123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef", 16).unwrap();
    let mut total = BigInt::from(0);
    for worker in 0..8 {
        let mut mine = BigInt::from(worker);
        for i in 0..16u32 {
            let mut x: BigInt = (&start << (i * 40)) ^ &mine;
            for _ in 0..40 {
                x = x * 3 + &start;
                if x > BigInt::from(1) << 2000u32 {
                    x >>= 1900u32;
                }
            }
            mine += &x;
            total += x;
        }
    }
    let (sanitized, released) = (common::Dir::new("bigint-sanitize"), common::Dir::new("bigint-release"));
    std::thread::scope(|scope| {
        scope.spawn(|| {
            common::copy_package(&fixture, sanitized.path());
            let run = common::kamotsu_without_lean(sanitized.path(), &["test", "--native", "--sanitize"]);
            assert_eq!(run.code, 0, "{}", run.summary());
        });
        let pkg = released.path();
        common::copy_package(&fixture, pkg);
        let policy = services_common::write_policy(pkg, &["io", "alloc", "thread"], None);
        let (ofuda, executable) = services_common::released_and_verified(pkg, "bigthreads", policy);
        for _ in 0..5 {
            assert_eq!(String::from_utf8_lossy(&Command::new(&executable).output().unwrap().stdout), format!("{total}\n"));
        }
        let clean = common::Dir::new("bigint-locked");
        common::copy_package(pkg, clean.path());
        let run = common::kamotsu_without_lean(clean.path(), &["build", "--locked", "--release", "--unreviewed"]);
        assert_eq!(run.code, 0, "{}", run.summary());
        let rebuilt = common::released_executable(clean.path(), "bigthreads");
        assert_eq!(fs::read(&rebuilt.0).unwrap(), fs::read(&ofuda).unwrap());
        assert_eq!(fs::read(&rebuilt.1).unwrap(), fs::read(&executable).unwrap());

        // One changed byte in any evidence object is refused.
        let object = fs::read_dir(ofuda.with_extension("evidence")).unwrap().next().unwrap().unwrap().path();
        let mut bytes = fs::read(&object).unwrap();
        let middle = bytes.len() / 2;
        bytes[middle] ^= 1;
        fs::write(&object, bytes).unwrap();
        let args = ["verify", "--unreviewed", "--policy", policy, ofuda.to_str().unwrap(), executable.to_str().unwrap()];
        let refused = common::kamotsu_without_lean(pkg, &args);
        assert_eq!(refused.code, 1, "{}", refused.summary());
    });
}

/// `std::bigint` against num-bigint, from one bit to 16384 bits. The interpreter also evaluates
/// the digit loops' invariants, whose cost grows with the cube of the length, so it stops at 512.
#[test]
fn the_standard_functions_match_unbounded_arithmetic() {
    let (source, expected) = standard_functions(&[1, 64, 128, 256, 512]);
    let package = standard_package(&source);
    let run = common::kamotsu_without_lean(package.path(), &["run"]);
    assert_eq!(run.code, 0, "{}", run.summary());
    assert_eq!(first_difference(&run.stdout, &expected), None);

    let (source, expected) = standard_functions(&[1024, 4096, 16384]);
    let package = standard_package(&source);
    let checked = kamotsu::load(package.path()).unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
    for (mode, flags) in [(Mode::Release, "-O2"), (Mode::Checked, "-fsanitize=address,undefined")] {
        let out = native(checked.program(), mode, &[flags], "");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(first_difference(&out.stdout, &expected), None);
    }
}

fn standard_package(source: &str) -> common::Dir {
    let dir = common::Dir::new("bigint-std");
    fs::create_dir(dir.path().join("src")).unwrap();
    let manifest = PACKAGE.replace("[library]\nmodules = [\"bits\"]\n", "[capabilities]\nio = true\nalloc = true\n");
    fs::write(dir.path().join("Kamotsu.toml"), manifest).unwrap();
    fs::write(dir.path().join("src/main.mkt"), source).unwrap();
    dir
}

fn standard_functions(sizes: &[u32]) -> (String, String) {
    let mut body = String::new();
    let mut expected = String::new();
    for (i, bits) in sizes.iter().enumerate() {
        let power: BigInt = BigInt::from(1) << *bits;
        let x: BigInt = -(power + BigInt::from(3));
        let five = BigInt::from(5);
        writeln!(body, "let x{i}: BigInt = {x};").unwrap();
        for call in ["pow(x{i}, 3)", "min(x{i}, 5)", "max(x{i}, 5)"] {
            writeln!(body, "print_bigint(bigint::{}); println();", call.replace("{i}", &i.to_string())).unwrap();
        }
        writeln!(body, "show(bigint::abs(x{i}));").unwrap();
        write!(expected, "{}\n{}\n{}\n{}\ntrue\n", x.pow(3), (&x).min(&five), (&x).max(&five), x.magnitude()).unwrap();
    }
    for (text, value) in [("", "none"), ("007", "7"), ("-7", "none"), ("7 ", "none"), ("0", "0"), (":", "none"), ("/", "none"), ("1x2", "none")] {
        writeln!(body, "parsed(b\"{text}\");").unwrap();
        writeln!(expected, "{value}").unwrap();
    }
    body.push_str("print_bigint(bigint::pow(0, 0)); println();\nprint_bigint(bigint::pow(-2, 101)); println();\nshow(0);\n");
    write!(expected, "1\n{}\n0\ntrue\n", BigInt::from(-2).pow(101)).unwrap();
    let source = format!(
        "use std::bigint;
        // Print the digits, and whether they parse back to n.
        fn show(n: BigUint) uses io, alloc {{
            match bigint::to_decimal(n) {{
                Ok(text) => {{
                    let same = match bigint::parse(&text) {{ Some(m) => m == n, None => false }};
                    print_bytes(&text); println();
                    print_bool(same); println();
                }}
                Err(_) => {{ print_str(\"allocation failed\"); println(); }}
            }}
        }}
        fn parsed(text: &[u8]) uses io {{
            match bigint::parse(&text) {{
                Some(n) => {{ print_biguint(n); println(); }}
                None => {{ print_str(\"none\"); println(); }}
            }}
        }}
        fn main() uses io, alloc {{\n{body}}}\n"
    );
    (source, expected)
}
