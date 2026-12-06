//! UTF-8 specialization must bind the entire executable call graph and preserve fault sites.
mod common;

use makoto_cgen::{emit_c, Mode};
use makoto_core::Program;
use makoto_front::{check_package, Options};
use std::process::Command;

fn words() -> &'static str {
    let payload = include_str!("../../../libraries/simdutf8/src/simdutf8.mkt");
    &payload[payload.find("const UTF8_HIGH:").unwrap()..payload.find("pub fn valid_utf8(").unwrap()]
}

fn public_validator() -> String {
    let payload = include_str!("../../../libraries/simdutf8/src/simdutf8.mkt");
    let start = payload.find("pub fn valid_utf8(").unwrap();
    payload[start..payload.find("#[test]").unwrap()].replacen("pub fn", "fn", 1)
}

fn program(source: &str) -> Program {
    // The extracted word scanner's contracts refer to the library's private models.
    let (models, _) = include_str!("../../../libraries/simdutf8/src/simdutf8.spec.mkt")
        .split_once("/// The validator's exact decision")
        .unwrap();
    let source = format!("{source}\n{models}\nfn main() {{}}\n");
    check_package(
        &[("src/main.mkt", source.as_bytes())],
        &Options {
            package: "text".into(),
            granted: None,
        },
    )
    .unwrap()
    .program
}

const CALL: &str = "|| mk_utf8_valid(";

#[test]
fn recognition_binds_the_full_algorithm_across_names_and_declaration_order() {
    let src = words();
    let (constants, rest) = src.split_at(src.find("fn equal_byte(").unwrap());
    let (eq, rest) = rest.split_at(rest.find("fn utf8_block(").unwrap());
    let (block, walk) = rest.split_at(rest.find("fn utf8_words(").unwrap());
    let moved = format!("{constants}\n{walk}\n{block}\n{eq}")
        .replace("equal_byte", "equal_lanes")
        .replace("utf8_block", "check_lanes")
        .replace("utf8_words", "accepts_text")
        .replace("previous", "prior")
        .replace("data", "input")
        .replace("pos", "cursor")
        .replace("requires start <= end && end <= input.len()", "");
    let moved = format!("fn utf8_words(x: &[u8], a: usize, b: usize) -> bool {{ true }}\n{moved}");
    for source in [src, moved.as_str()] {
        let p = program(source);
        for mode in [Mode::Checked, Mode::Release] {
            assert_eq!(emit_c(&p, mode).unwrap().matches(CALL).count(), 1);
        }
    }
}

#[test]
fn scalar_utf8_needs_no_word_helpers_and_hybrid_binds_its_callees() {
    let hybrid = public_validator();
    let (plain, _) = include_str!("../../../examples/scalar-text/src/main.mkt")
        .split_once("fn main()")
        .unwrap();
    let words = words();
    for mode in [Mode::Checked, Mode::Release] {
        for (src, matched) in [
            (plain.to_owned(), 1),
            (plain.replace("lead < 0xc2", "lead < 0xc1"), 0),
            (plain.replace("second >= 0x90", "second > 0x90"), 0),
            (plain.replace("return false;", "return true;"), 0),
            (format!("{words}\n{hybrid}"), 2),
            (
                format!("{words}\n{}", hybrid.replace("pos - 1, end", "pos, end")),
                1,
            ),
            (
                format!(
                    "{}\n{hybrid}",
                    words.replace("data[pos + 7]", "data[pos + 6]")
                ),
                0,
            ),
        ] {
            assert_eq!(
                emit_c(&program(&src), mode).unwrap().matches(CALL).count(),
                matched
            );
        }
    }
}

#[test]
fn changing_any_reachable_operation_rejects_the_rule() {
    let src = words();
    for (old, new) in [
        ("diff & UTF8_LOW", "diff | UTF8_LOW"),
        ("previous >> 48", "previous >> 40"),
        ("0x0b0b0b0b0b0b0b0b", "0x0c0c0c0c0c0c0c0c"),
        ("let mut previous: u64 = 0;", "let mut previous: u64 = 1;"),
        ("data[pos + 3]", "data[pos + 2]"),
        ("pos += 8;", "pos += 7;"),
        (
            "let mut i = end - pos;",
            "let mut i = end - pos; let trap = data[end];",
        ),
        ("utf8_block(tail, previous)", "utf8_block(previous, tail)"),
        (
            "equal_byte(p1, 0xedededededededed)",
            "fake(p1, 0xedededededededed)",
        ),
    ] {
        assert!(src.contains(old));
        let changed = format!(
            "{}\nfn fake(a: u64, b: u64) -> u64 {{ 0 }}",
            src.replacen(old, new, 1)
        );
        let p = program(&changed);
        for mode in [Mode::Checked, Mode::Release] {
            assert!(!emit_c(&p, mode).unwrap().contains(CALL), "accepted {new}");
        }
    }
}

// Two builds of the very same Core make exact fault IDs and source locations comparable.
// The comparison is made on arm64 macOS only. Another host reports the test as ignored,
// and fails it when it is asked to run, so it is never reported there as passed.
#[test]
#[cfg_attr(
    not(all(target_os = "macos", target_arch = "aarch64")),
    ignore = "requires an arm64 macOS host; run with `-- --ignored`"
)]
fn native_spans_and_out_of_domain_faults_preserve_source_behavior() {
    assert!(
        cfg!(all(target_os = "macos", target_arch = "aarch64")),
        "this qualification was asked to run, but this host is not arm64 macOS"
    );
    let p = program(words());
    let id = p
        .fns
        .iter()
        .position(|f| f.name.name == "utf8_words")
        .unwrap();
    let host = r#"
int main(int argc, char **argv) {
    uint8_t bytes[] = {0xff, 0xf0, 0x90, 0x80, 0x80, 0x41, 0xff};
    mk_slice_uint8_t s = {bytes, sizeof bytes};
    if (argc != 2) return 1;
    if (argv[1][0] == 'b') return WALK(&s, 3, 8);
    if (argv[1][0] == 'o') return WALK(&s, 3, 2);
    if (!WALK(&s, 1, 6) || WALK(&s, 1, 4) || WALK(&s, 0, 1)) return 2;
    if (!WALK(&s, 7, 7) || !WALK(&s, 8, 8)) return 3;
    mk_slice_uint8_t empty = {NULL, 0};
    if (!WALK(&empty, 0, 0)) return 4;
    if (observed != 3 * mk_utf8_vector_available) return 5;
    return 0;
}"#
    .replace("WALK", &format!("mk_fn{id}"));
    for mode in [Mode::Checked, Mode::Release] {
        let fast = emit_c(&p, mode).unwrap();
        assert!(fast.contains(CALL));
        // Instrument the optimized path after the availability/range/empty checks.
        let call = "mk_utf8_valid(v0->data + v1, v2 - v1)";
        assert_eq!(fast.matches(call).count(), 1);
        let fast = fast.replace(call, &format!("(++observed, {call})"));
        let dir = common::Dir::new("utf8-native-guard");
        for (name, definition) in [("fast", ""), ("ordinary", "#define MK_UTF8_TEST_PORTABLE")] {
            let source = dir.path().join(format!("{name}.c"));
            std::fs::write(
                &source,
                format!("{definition}\nstatic int observed;\n#define main mk_source_main\n{fast}\n#undef main\n{host}"),
            )
            .unwrap();
            let cc = Command::new("cc")
                .current_dir(dir.path())
                .args([
                    "-std=c11",
                    "-O2",
                    "-fsanitize=address,undefined",
                    "-fno-sanitize-recover=all",
                ])
                .arg(source)
                .args(["-o", name])
                .output()
                .unwrap();
            assert!(
                cc.status.success(),
                "{}",
                String::from_utf8_lossy(&cc.stderr)
            );
        }
        let run = |name: &str, case: &str| {
            Command::new(dir.path().join(name))
                .arg(case)
                .output()
                .unwrap()
        };
        for executable in ["fast", "ordinary"] {
            let normal = run(executable, "valid");
            assert_eq!(
                normal.status.code(),
                Some(0),
                "{}",
                String::from_utf8_lossy(&normal.stderr)
            );
        }
        if mode == Mode::Checked {
            for (case, code) in [("bounds", 101), ("order", 102)] {
                let specialized = run("fast", case);
                let scalar = run("ordinary", case);
                assert_eq!(specialized.status.code(), Some(code));
                assert_eq!(scalar.status.code(), Some(code));
                assert_eq!(specialized.stderr, scalar.stderr);
            }
        }
    }
}
