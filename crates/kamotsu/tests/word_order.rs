//! Every entry for an order of two words gives the interpreter's rank.
//!
//! The interpreter runs the checked program and is the reference for the C export and all
//! inline Rust. A caller that has no last words compares the first ones alone, as if each
//! were repeated. A caller that has yet to read them does so once on a tie, and never otherwise.
mod common;
use makoto_cgen::{Mode, emit_library_bundle, target::Target};
use makoto_core::{FnId, IntTy, Program};
use makoto_front::{LanguageProfile, Options, check_linked_package_as};
use makoto_interp::{Interpreter, Outcome, Value};
use std::{fmt::Write as _, fs, path::Path, process::Command};

/// The word type, the result type and the rank of equal keys.
const ORDERS: [(IntTy, &str, u8); 5] = [
    (IntTy::U64, "u8", 1),
    (IntTy::I64, "u8", 2),
    (IntTy::U32, "u32", 1),
    (IntTy::I16, "u64", 2),
    (IntTy::U8, "u16", 1),
];

fn source() -> String {
    let mut source = String::from("fn main() {}\n");
    for (ty, result, equal) in ORDERS {
        let (ty, less, more) = (ty.name(), equal - 1, equal + 1);
        write!(
            source,
            "fn rank_{ty}(x: {ty}, y: {ty}) -> {result} {{
                if x < y {{ {less} }} else if x == y {{ {equal} }} else {{ {more} }}
            }}
            pub fn pair_{ty}(a: {ty}, b: {ty}, c: {ty}, d: {ty}) -> {result} {{
                if a == c {{ rank_{ty}(b, d) }} else {{ rank_{ty}(a, c) }}
            }}\n"
        )
        .unwrap();
    }
    source
}

/// All combinations of limits, then pseudorandom words of which half tie first.
fn cases(ty: IntTy) -> Vec<[i128; 4]> {
    let (min, max) = (ty.min(), ty.max());
    let limits = [min, min + 1, max / 2, max / 2 + 1, max - 1, max];
    let mut cases = Vec::new();
    for a in limits {
        for b in limits {
            for c in limits {
                for d in limits {
                    cases.push([a, b, c, d]);
                }
            }
        }
    }
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut word = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        // Few high bits, so that equal and adjacent words are common as well.
        let bits = state >> (state % 3 * 20);
        min + i128::from(bits) % (max - min + 1)
    };
    for i in 0..2000 {
        let [a, b, c, d] = [word(), word(), word(), word()];
        cases.push([
            a,
            b,
            if i % 2 == 0 { a } else { c },
            if i % 8 < 2 { b } else { d },
        ]);
    }
    cases
}

fn run(mut compiler: Command, exe: &Path) {
    let build = compiler.arg("-o").arg(exe).output().unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let out = Command::new(exe).output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn early_and_late_last_words_have_the_interpreters_rank() {
    let p: Program = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", source().as_bytes())],
        &Options {
            package: "word-order".into(),
            granted: None,
        },
        &[],
    )
    .unwrap_or_else(|diagnostics| panic!("{diagnostics:?}"))
    .program;
    let library =
        emit_library_bundle(&p, Mode::Release, &["main".into()].into(), Target::Portable).unwrap();
    let interpreter = Interpreter::new(&p).unwrap();
    let mut c = format!("{}\n#include <stdio.h>\n", library.source);
    let mut rust: String = library.rust_inline.values().map(String::as_str).collect();
    let (mut c_main, mut rust_main) = (String::new(), String::new());
    for (ty, result, equal) in ORDERS {
        let name = format!("pair_{}", ty.name());
        let id = FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
        let cases = cases(ty);
        let ranks = |cases: &[[i128; 4]]| -> Vec<i128> {
            let inputs: Vec<_> = cases
                .iter()
                .map(|words| (words.map(|n| Value::Int(n, ty)).to_vec(), Vec::new()))
                .collect();
            let runs = interpreter.run_function_batch(id, &inputs).unwrap();
            runs.into_iter()
                .map(|run| match run.outcome {
                    Outcome::Returned(Value::Int(rank, _)) => rank,
                    other => panic!("{other:?}"),
                })
                .collect()
        };
        let both = ranks(&cases);
        // Without last words, each first word stands for its own.
        let first = ranks(
            &cases
                .iter()
                .map(|&[a, _, c, _]| [a, a, c, c])
                .collect::<Vec<_>>(),
        );
        for rank in 0..3 {
            let rank = i128::from(equal) - 1 + rank;
            let ties = |tie: bool| {
                cases
                    .iter()
                    .zip(&both)
                    .any(|([a, _, c, _], r)| (a == c) == tie && *r == rank)
            };
            assert!(
                ties(true) && (ties(false) || rank == equal.into()),
                "{name} {rank}"
            );
        }

        let bits = ty.bits();
        let table: String = cases
            .iter()
            .zip(&both)
            .map(|(words, rank)| {
                let words = words.map(|n| format!("{}ull", n as u64));
                format!("{{{}, {rank}}},\n", words.join(", "))
            })
            .collect();
        writeln!(c, "static const uint64_t {name}[][5] = {{\n{table}}};").unwrap();
        writeln!(
            c_main,
            "for (size_t i = 0; i < sizeof {name} / sizeof *{name}; i++) {{
                const uint64_t *w = {name}[i];
                if ((uint64_t)mk_fn{}((uint{bits}_t)w[0], (uint{bits}_t)w[1], (uint{bits}_t)w[2], (uint{bits}_t)w[3]) != w[4]) {{
                    fprintf(stderr, \"{name} case %zu\\n\", i);
                    return 1;
                }}
            }}",
            id.0
        )
        .unwrap();

        let end = format!("_4main_{name}");
        let symbol = library
            .rust_inline
            .keys()
            .find(|k| k.ends_with(&end))
            .expect(&name);
        let ty = ty.name();
        let table: String = cases
            .iter()
            .zip(both.iter().zip(&first))
            .map(|([a, b, c, d], (both, first))| {
                format!("({a}, {b}, {c}, {d}, {both}, {first}),\n")
            })
            .collect();
        writeln!(
            rust,
            "static {}: &[({ty}, {ty}, {ty}, {ty}, {result}, {result})] = &[\n{table}];",
            name.to_uppercase()
        )
        .unwrap();
        writeln!(
            rust_main,
            "for &(a, b, c, d, both, first) in {table} {{
                let rank = |order: std::cmp::Ordering| (order as i8 + {equal}) as {result};
                let case = (\"{name}\", a, b, c, d);
                assert_eq!({symbol}(a, b, c, d), both, \"{{case:?}}\");
                assert_eq!(rank(ordering_{symbol}(a, c, Some((b, d)))), both, \"{{case:?}}\");
                assert_eq!(rank(ordering_{symbol}(a, c, None)), first, \"{{case:?}}\");
                let mut reads = 0;
                let late = lazy_ordering_{symbol}(a, c, Some(|| {{ reads += 1; (b, d) }}));
                assert_eq!((rank(late), reads), (both, i32::from(a == c)), \"{{case:?}}\");
                let none = lazy_ordering_{symbol}(a, c, None::<fn() -> ({ty}, {ty})>);
                assert_eq!(rank(none), first, \"{{case:?}}\");
            }}",
            table = name.to_uppercase()
        )
        .unwrap();
    }

    let dir = common::Dir::new("word-order");
    let exe = dir.path().join("case");
    let unit = dir.path().join("case.c");
    fs::write(
        &unit,
        format!("{c}int main(void) {{\n{c_main}return 0;\n}}\n"),
    )
    .unwrap();
    for flags in [["-O2", "-fwrapv"], ["-O1", "-fsanitize=address,undefined"]] {
        let mut cc = Command::new("cc");
        cc.args(["-std=c11", "-fno-strict-aliasing"])
            .args(flags)
            .arg(&unit);
        run(cc, &exe);
    }
    let unit = dir.path().join("case.rs");
    fs::write(&unit, format!("{rust}fn main() {{\n{rust_main}}}\n")).unwrap();
    for flags in [
        ["-Copt-level=0", "-Awarnings"],
        ["-Copt-level=3", "-Awarnings"],
    ] {
        let mut rustc = Command::new("rustc");
        rustc.arg("--edition=2024").args(flags).arg(&unit);
        run(rustc, &exe);
    }
}
