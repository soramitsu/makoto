//! Exercise scalar loop range guards on data-dependent reductions and their exact faults.
mod common;

use makoto_cgen::{emit_c, Mode};
use makoto_front::{check_package, Options};
use std::{fs, process::Command};

const FOLD: &str = r#"
fn fold(data: &[u8], at: usize, end: usize, start: usize) -> u64 {
    let mut acc: u64 = 0;
    let mut i = start;
    while i < end
        invariant i <= end
        decreases end - i
    {
        acc = (acc *% 3) +% (data[at + i] as u64);
        i += 1;
    }
    acc
}
fn main() {}
"#;

fn compile(source: &str, mode: Mode) -> (String, usize) {
    let p = check_package(
        &[("src/main.mkt", source.as_bytes())],
        &Options {
            package: "sum".into(),
            granted: None,
        },
    )
    .unwrap()
    .program;
    let id = p.fns.iter().position(|f| f.name.name == "fold").unwrap();
    (emit_c(&p, mode).unwrap(), id)
}

#[test]
fn scalar_range_guard_preserves_results_overflow_and_bounds_faults() {
    let guard = "if ((v1 <= v0->len && v2 <= v0->len - v1))";
    let dir = common::Dir::new("scalar-range");
    for mode in [Mode::Checked, Mode::Release] {
        let (c, id) = compile(FOLD, mode);
        assert!(c.contains(guard));
        let host = r#"
int main(int argc, char **argv) {
    (void)argc;
    uint8_t data[] = {1, 2, 3, 4};
    mk_slice_uint8_t input = {data, 4};
    switch (argv[1][0]) {
        case 'v': return CALL(&input, 1, 3, 0) != 31;
        case 'z': return CALL(&input, UINT64_MAX, 1, 1) != 0;
        case 'b': return (int)CALL(&input, 2, 3, 1);
        default: return (int)CALL(&input, UINT64_MAX, 2, 1);
    }
}"#
        .replace("CALL", &format!("mk_fn{id}"));
        for (exe, body) in [("fast", c.clone()), ("ref", c.replace(guard, "if (0)"))] {
            let src = format!("#define main package_main\n{body}\n#undef main\n{host}");
            fs::write(dir.path().join("program.c"), src).unwrap();
            assert!(Command::new("cc")
                .current_dir(dir.path())
                .args([
                    "-std=c11",
                    "-O2",
                    "-fsanitize=undefined",
                    "-fno-sanitize-recover=all",
                    "program.c",
                    "-o",
                    exe
                ])
                .status()
                .unwrap()
                .success());
        }
        for (case, expected) in [("v", 0), ("z", 0), ("b", 101), ("o", 102)] {
            let run = |exe| {
                Command::new(dir.path().join(exe))
                    .arg(case)
                    .output()
                    .unwrap()
            };
            let optimized = run("fast");
            assert_eq!(optimized, run("ref"));
            if mode == Mode::Checked || expected == 0 {
                assert_eq!(optimized.status.code(), Some(expected), "{case}");
            }
        }
    }

    let changed = FOLD.replace("acc = (acc", "i = end; acc = (acc");
    assert!(!compile(&changed, Mode::Checked).0.contains(guard));
    let overwritten = FOLD
        .replace("acc = (acc", "let mut j = at + i; j = end; acc = (acc")
        .replace("data[at + i]", "data[j]");
    assert!(!compile(&overwritten, Mode::Checked).0.contains(guard));
    assert!(compile(&FOLD.replace("i += 1", "i += 2"), Mode::Checked)
        .0
        .contains(guard));
}

#[test]
fn byte_scans_preserve_every_branch_and_the_first_bounds_fault() {
    let source = r#"fn fold(data: &[u8], start: usize, end: usize) -> u64 {
        let mut i = start;
        let mut state = 1u64;
        while i < end invariant start <= i <= end decreases end - i {
            let byte = data[i];
            i += 1;
            if byte PRED { state = state *% 31 +% (i as u64); }
        }
        state
    }
    fn main() {}"#;
    const HOST: &str = r#"
int main(int argc, char **argv) {
    uint8_t bytes[195];
    mk_slice_uint8_t data = {bytes, sizeof bytes};
    if (argc > 1) return (int)CALL(&data, sizeof bytes - 1, sizeof bytes + 1);
    for (size_t base = 0; base < 5; ++base) {
        for (size_t hit = 0; hit <= sizeof bytes; ++hit) {
            for (size_t i = 0; i < sizeof bytes; ++i) bytes[i] = i == hit ? HIT : MISS;
            for (size_t end = base; end <= sizeof bytes; ++end) {
                uint64_t expected = 1;
                if (base <= hit && hit < end) expected = 31 + hit + 1;
                if (CALL(&data, base, end) != expected) return 1;
            }
        }
    }
    uint64_t expected = 1;
    for (size_t i = 0; i < sizeof bytes; ++i) {
        bytes[i] = i % 61 < 2 ? HIT : MISS;
        if (bytes[i] == HIT) expected = expected * 31 + i + 1;
    }
    if (CALL(&data, 0, sizeof bytes) != expected) return 2;
    return 0;
}"#;
    let dir = common::Dir::new("byte-scan");
    for (predicate, hit, miss) in [
        (">= 128", 255, 127),
        ("> 127", 128, 0),
        ("< 128", 0, 128),
        ("<= 127", 127, 255),
        ("!= 21", 22, 21),
    ] {
        let src = source.replace("PRED", predicate);
        for mode in [Mode::Checked, Mode::Release] {
            let (generated, id) = compile(&src, mode);
            assert!(generated.contains("__builtin_memcpy(words,"));
            assert!(generated.contains("uint64_t words[8];"));
            let host = HOST
                .replace("CALL", &format!("mk_fn{id}"))
                .replace("HIT", &hit.to_string())
                .replace("MISS", &miss.to_string());
            fs::write(
                dir.path().join("program.c"),
                format!("#define main package_main\n{generated}\n#undef main\n{host}"),
            )
            .unwrap();
            assert!(Command::new("cc")
                .current_dir(dir.path())
                .args([
                    "-std=c11",
                    "-O2",
                    "-fsanitize=address,undefined",
                    "program.c",
                    "-o",
                    "scan"
                ])
                .status()
                .unwrap()
                .success());
            let bin = dir.path().join("scan");
            assert!(Command::new(&bin).status().unwrap().success());
            if mode == Mode::Checked {
                let fault = Command::new(&bin).arg("out-of-range").output().unwrap();
                assert_eq!(fault.status.code(), Some(101));
                assert!(String::from_utf8_lossy(&fault.stderr).contains(".bounds."));
            }
        }
    }
    for changed in [
        source.replace("i += 1;", "i += 2;"),
        source.replace("data[i]", "data[start]"),
        source
            .replace("start: usize", "i: &mut usize")
            .replace("let mut i = start;", "")
            .replace("start <= i <= end", "i <= end"),
        source.replace("if byte PRED", "state += 1; if byte PRED"),
        source.replace("(i as u64); }", "(i as u64); } else { state = 0; }"),
    ] {
        let (c, _) = compile(&changed.replace("PRED", ">= 128"), Mode::Checked);
        assert!(!c.contains("__builtin_memcpy(words,"));
    }
}

const WINDOW: &str = r#"
fn fold(data: &[u8], start: usize, end: usize) -> u64 {
    let mut pos = start;
    let mut acc = 1u64;
    while end - pos >= 4
        invariant start <= pos <= end
        decreases end - pos
    {
        let first = data[pos];
        let last = data[pos + OFFSET];
        acc = (acc *% 31) +% (first as u64) +% (last as u64);
        if first == 255 { return acc; }
        pos += 4;
    }
    acc
}
fn main() {}"#;

#[test]
fn remaining_windows_preserve_offsets_early_returns_and_fault_sites() {
    const HOST: &str = r#"
int main(int argc, char **argv) {
    uint8_t bytes[25];
    mk_slice_uint8_t data = {bytes, sizeof bytes};
    for (size_t i = 0; i < sizeof bytes; ++i) bytes[i] = (uint8_t)i;
    if (argc > 1) {
        switch (argv[1][0]) {
            case 'u': return (int)CALL(&data, 5, 4);
            case 'b': data.len = 4; return (int)CALL(&data, 0, 12);
            case 'e':
                data.len = 5;
                bytes[0] = 255;
                return CALL(&data, 0, 12) != 31 + 255 + OFFSET;
            case 'z': return CALL(&data, UINT64_MAX, UINT64_MAX) != 1;
        }
    }
    for (size_t marker = 0; marker <= sizeof bytes; ++marker) {
        if (marker < sizeof bytes) bytes[marker] = 255;
        for (size_t start = 0; start < sizeof bytes; ++start) {
            for (size_t end = start; end < sizeof bytes; ++end) {
                uint64_t expected = 1;
                for (size_t i = start; end - i >= 4; i += 4) {
                    expected = expected * 31 + bytes[i] + bytes[i + OFFSET];
                    if (bytes[i] == 255) break;
                }
                if (CALL(&data, start, end) != expected) return 1;
            }
        }
        if (marker < sizeof bytes) bytes[marker] = (uint8_t)marker;
    }
    return 0;
}"#;
    let dir = common::Dir::new("remaining-windows");
    for offset in ["3", "4"] {
        for mode in [Mode::Checked, Mode::Release] {
            let (generated, id) = compile(&WINDOW.replace("OFFSET", offset), mode);
            let guard = generated
                .lines()
                .map(str::trim)
                .find(|line| line.starts_with("if (") && line.contains("<= v0->len"))
                .expect("remaining-window guard");
            assert!(guard.contains("<= v2 && "));
            assert!(guard.contains("v2 <= v0->len"));
            assert_eq!(guard.contains("v0->len - UINT64_C(4)"), offset == "4");
            let scalar = generated.replacen(guard, "if (0) {", 1);
            let host = HOST
                .replace("OFFSET", offset)
                .replace("CALL", &format!("mk_fn{id}"));
            for (name, body) in [("optimized", &generated), ("scalar", &scalar)] {
                fs::write(
                    dir.path().join("program.c"),
                    format!("#define main package_main\n{body}\n#undef main\n{host}"),
                )
                .unwrap();
                assert!(Command::new("cc")
                    .current_dir(dir.path())
                    .args([
                        "-std=c11",
                        "-O2",
                        "-fsanitize=address,undefined",
                        "-fno-sanitize-recover=all",
                        "program.c",
                        "-o",
                        name
                    ])
                    .status()
                    .unwrap()
                    .success());
            }
            for (case, status) in [
                ("", 0),
                ("early", 0),
                ("zero", 0),
                ("bounds", 101),
                ("underflow", 102),
            ] {
                if status != 0 && mode != Mode::Checked {
                    continue;
                }
                let run = |name| {
                    let mut cmd = Command::new(dir.path().join(name));
                    if !case.is_empty() {
                        cmd.arg(case);
                    }
                    cmd.output().unwrap()
                };
                let optimized = run("optimized");
                assert_eq!(optimized, run("scalar"), "case {case}, offset {offset}");
                assert_eq!(
                    optimized.status.code(),
                    Some(status),
                    "case {case}, offset {offset}: {optimized:?}"
                );
            }
        }
    }
}

#[test]
fn remaining_window_rejects_mismatched_strides_and_cursor_mutation() {
    let source = WINDOW.replace("OFFSET", "3");
    for changed in [
        source.replace("pos += 4", "pos += 5"),
        source.replace("pos += 4", "pos = end; pos += 4"),
        source
            .replace("start: usize", "pos: &mut usize")
            .replace("let mut pos = start;", "")
            .replace("start <= pos <= end", "pos <= end"),
        source
            .replace("pos += 4", "change(&mut pos); pos += 4")
            .replace(
                "fn main()",
                "fn change(x: &mut usize) { x = 0; }\nfn main()",
            ),
    ] {
        let (generated, _) = compile(&changed, Mode::Checked);
        assert!(
            !generated
                .lines()
                .any(|line| line.trim_start().starts_with("if (") && line.contains("<= v0->len")),
            "unexpected window guard for {changed}"
        );
    }
}
