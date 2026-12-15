//! The process allocator bounds bytes. A refused element count must not
//! consume a failure meant for the next real allocation.
#[cfg(unix)]
mod common;

use makoto_core::Program;
use makoto_front::{check_linked_package_as, source_map, LanguageProfile, Options};
use makoto_interp::{AllocFailure, Interpreter};
use std::fmt::Write;

const BYTES: u64 = 1 << 62;

// Independent expected C strides, including the store's pair of vector headers.
const CASES: &[(&str, u64)] = &[
    ("u8", 1),
    ("u16", 2),
    ("u64", 8),
    ("u128", 16),
    ("[u32; 0]", 1),
    ("[u8; 3]", 3),
    ("Option<u64>", 16),
    ("Option<Box<u8>>", 8),
    ("Option<Shared<u8>>", 8),
    ("Option<Option<Box<u8>>>", 16),
    ("Vec<u8>", 24),
    ("Padded", 24),
    ("Wide", 48),
    ("Tag", 4),
    ("Payload", 32),
    ("Entry", 48),
    ("Node", 16),
    ("Count", 4),
    ("Atomic<u64>", 8),
    ("Mutex<u64>", 16),
];

fn program(extra: u64) -> Program {
    let mut source = String::from(
        r#"
type Count = u32 where self > 0;
struct Padded { a: u8, b: u64, c: u8 }
struct Wide { a: u8, b: u128, c: u8 }
enum Tag { Left, Right }
enum Payload { Empty, Pair(u8, u64), Many([u8; 17]) }
struct Entry { key: Vec<u8>, value: Vec<u8> }
struct Node { rest: Option<Box<Node>>, n: u32 }

fn main() -> u8 uses io, alloc {
"#,
    );
    for (i, (ty, stride)) in CASES.iter().enumerate() {
        let count = BYTES / stride + extra;
        writeln!(
            source,
            r#"
    let mut v{i}: Vec<{ty}> = vec_new();
    let ok{i} = vec_try_reserve(&mut v{i}, {count});
    print_bool(ok{i});
    print_uint(vec_capacity(&v{i}) as u64);
    println();"#
        )
        .unwrap();
    }
    source.push_str(
        r#"
    let mut small: Vec<u8> = vec_new();
    let last = vec_try_reserve(&mut small, 1);
    print_bool(last);
    print_uint(vec_capacity(&small) as u64);
    println();
    0
}
"#,
    );
    let files = [("src/main.mkt", source.as_bytes())];
    let options = Options {
        package: "reserve".into(),
        granted: None,
    };
    let checked = check_linked_package_as(LanguageProfile::V0_2, &files, &options, &[])
        .unwrap_or_else(|ds| panic!("{}", ds.render(&source_map(&files))));
    makoto_validate::validate(&checked.program).unwrap();
    checked.program
}

fn transcript(output: &[u8], granted: bool, small: bool) {
    let mut lines = std::str::from_utf8(output).unwrap().split_inclusive('\n');
    for (ty, stride) in CASES {
        let expected = if granted {
            format!("true{}\n", BYTES / stride)
        } else {
            "false0\n".into()
        };
        assert_eq!(
            lines.next(),
            Some(expected.as_str()),
            "Vec<{ty}> with stride {stride}"
        );
    }
    assert_eq!(
        lines.next(),
        Some(if small { "true1\n" } else { "false0\n" })
    );
    assert_eq!(lines.next(), None);
}

fn interpret(p: &Program, failure: AllocFailure, attempts: u64, granted: bool, small: bool) {
    let mut output = Vec::new();
    let entry = Interpreter::new(p)
        .unwrap()
        .with_alloc_failure(failure)
        .run_entry(&mut output)
        .unwrap();
    let run = &entry.run;
    assert!(
        run.contracts_ok()
            && run.unknown.is_empty()
            && run.conformance.is_empty()
            && run.dropped_records == 0,
        "{entry:?}"
    );
    assert_eq!(entry.exit_status, Some(0));
    assert!(run.stderr.is_empty());
    assert_eq!(output, run.output);
    transcript(&output, granted, small);
    assert_eq!(run.allocations, attempts, "{failure:?}");
}

#[test]
fn over_limit_refuses_without_consulting_the_allocator() {
    interpret(&program(1), AllocFailure::Never, 1, false, true);
}

#[test]
fn over_limit_preserves_the_first_failure_for_the_small_reserve() {
    interpret(&program(1), AllocFailure::At(0), 1, false, false);
}

#[test]
fn the_last_representable_count_reaches_the_allocator() {
    // The interpreter only updates the logical capacity. No elements are pushed.
    interpret(
        &program(0),
        AllocFailure::Never,
        CASES.len() as u64 + 1,
        true,
        true,
    );
}

#[cfg(unix)]
#[test]
fn compiled_reserve_honors_the_element_stride() {
    use makoto_cgen::{emit_c, Mode};
    use std::{fs, process::Command};

    // Only the final one-byte request can reach the host. Refuse every
    // synthetic boundary request and check the exact size and order.
    let harness = r#"
#include <stdint.h>
#include <stdlib.h>
static const uint64_t expected[] = { SIZES 1 };
static size_t attempts;
static int fail_small;
static void *probe(size_t n, size_t size) {
    if (n != 1 || attempts >= sizeof expected / sizeof expected[0] ||
        size != expected[attempts++]) exit(2);
    if (size != 1 || fail_small) return NULL;
    return calloc(1, 1);
}
#define calloc probe
#define main reserve_main
#include "reserve.c"
#undef main
#undef calloc
int main(int argc, char **argv) {
    fail_small = argc > 1;
    int status = reserve_main();
    return attempts == sizeof expected / sizeof expected[0] ? status : 3;
}
"#;
    let dir = common::Dir::new("reserve");
    for extra in [0, 1] {
        let p = program(extra);
        let mut sizes = String::new();
        if extra == 0 {
            for (_, stride) in CASES {
                write!(sizes, "UINT64_C({}), ", BYTES / stride * stride).unwrap();
            }
        }
        fs::write(dir.path().join("probe.c"), harness.replace("SIZES", &sizes)).unwrap();
        for mode in [Mode::Checked, Mode::Release] {
            fs::write(dir.path().join("reserve.c"), emit_c(&p, mode).unwrap()).unwrap();
            let cc = Command::new("cc")
                .current_dir(dir.path())
                .args(["-std=c11", "-O2", "probe.c", "-o", "probe"])
                .output()
                .unwrap();
            assert!(
                cc.status.success(),
                "{mode:?}: {}",
                String::from_utf8_lossy(&cc.stderr)
            );
            for fail in [false, true] {
                let mut command = Command::new(dir.path().join("probe"));
                if fail {
                    command.arg("fail");
                }
                let out = command.output().unwrap();
                assert_eq!(
                    out.status.code(),
                    Some(0),
                    "{mode:?} extra={extra} fail={fail}: {out:?}"
                );
                assert!(out.stderr.is_empty(), "{out:?}");
                transcript(&out.stdout, false, !fail);
            }
        }
    }
}
