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

const DOT: &str = r#"
fn fold(x: &[u32], y: &[u32], start: usize) -> u32 uses io {
    let mut sum = 0u32;
    let mut i = start;
    while i < x.len() invariant i <= x.len() decreases x.len() - i {
        sum = sum +% x[i] *% y[i];
        print_str(".");
        i += 1;
    }
    sum
}
fn main() {}
"#;

#[test]
fn slice_length_reductions_preserve_prefix_output_and_invalid_ranges() {
    let saved = DOT.replace("while i < x.len()", "let n = x.len(); while i < n");
    check_dot_ranges(DOT, true);
    check_dot_ranges(&saved, false);
}

fn check_dot_ranges(source: &str, direct: bool) {
    let dir = common::Dir::new("length-reduction");
    let host = r#"
int main(int argc, char **argv) {
    (void)argc;
    uint32_t a[] = {2,3,4}, b[] = {5,7,11,13};
    mk_slice_uint32_t x = {a, 3}, y = {b, 3};
    uint64_t start = 0;
    switch (argv[1][0]) {
        case 'l': y.len = 4; break;
        case 's': start = 1; break;
        case 'z': x.len = y.len = 0; x.data = y.data = NULL; break;
        case 'e': y.len = 0; y.data = NULL; start = UINT64_MAX; break;
        case 'b': y.len = 1; break;
    }
    return (int)CALL(&x, &y, start);
}"#;
    for mode in [Mode::Release, Mode::Checked] {
        let (c, id) = compile(source, mode);
        let guard = c.lines().map(|s| s.trim().trim_end_matches(" {"))
            .find(|s| s.starts_with("if (") && s.ends_with(" <= v1->len)"))
            .expect("the reduction needs a loop-entry guard");
        assert_eq!(guard == "if (v0->len <= v1->len)", direct);
        for (name, unit) in [("fast", c.clone()), ("ordered", c.replace(guard, "if (0)"))] {
            let main = host.replace("CALL", &format!("mk_fn{id}"));
            fs::write(dir.path().join("unit.c"), format!("#define main package_main\n{unit}\n#undef main\n{main}")).unwrap();
            assert!(Command::new("cc").current_dir(dir.path())
                .args(["-std=c11", "-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all", "unit.c", "-o", name])
                .status().unwrap().success());
        }
        for (case, sum, prefix) in [("v",75,3), ("l",75,3), ("s",65,2), ("z",0,0), ("e",0,0), ("b",45,3)] {
            let run = |exe| Command::new(dir.path().join(exe)).arg(case).output().unwrap();
            let result = run("fast");
            assert_eq!(result, run("ordered"));
            if case == "b" && mode == Mode::Checked {
                assert_eq!(result.status.code(), Some(101));
                assert_eq!(result.stdout, b".");
                assert!(String::from_utf8_lossy(&result.stderr).contains(".bounds.1 src/main.mkt:"));
            } else {
                assert_eq!(result.status.code(), Some(sum));
                assert_eq!(result.stdout, vec![b'.'; prefix]);
                assert!(result.stderr.is_empty());
            }
        }
    }
}

#[test]
fn only_the_head_extent_proves_a_subscript_and_only_before_cursor_changes() {
    let self_only = DOT.replace("x[i] *% y[i]", "x[i]");
    for mode in [Mode::Release, Mode::Checked] {
        let c = compile(&self_only, mode).0;
        assert_eq!(c.matches("for (;;) {").count(), 1);
        assert!(!c.contains("v0->len <= v0->len"));
        assert!(!c.contains("% (") && !c.contains(", 101);"));
    }
    let borrowed = format!("fn set(i: &mut usize) {{ i = 0; }}\n{}", DOT.replace("sum = sum", "set(&mut i); sum = sum"));
    for changed in [
        DOT.replace("sum = sum", "i = y.len(); sum = sum"),
        borrowed,
        DOT.replace("sum = sum", "if i == start { i = y.len(); } sum = sum"),
        DOT.replace("i < x.len()", "i <= x.len()"),
    ] {
        let c = compile(&changed, Mode::Checked).0;
        assert!(!c.contains("v0->len <= v1->len"));
        assert!(c.contains(", 101);"));
    }
}

#[test]
fn an_early_return_skips_both_the_read_and_its_fault() {
    let source = DOT.replace("sum = sum", "if i == start { return 0; } sum = sum");
    let c = compile(&source, Mode::Checked).0;
    let (_, guarded) = c.split_once("if (v0->len <= v1->len)").unwrap();
    let (fast, fallback) = guarded.split_once("\n    else {").unwrap();
    assert!(fast.contains("return ") && !fast.contains(", 101);"));
    assert!(fallback.find("return ").unwrap() < fallback.find(", 101);").unwrap());
}

#[test]
fn saved_limits_are_checked_at_the_loop_entry_where_they_are_in_scope() {
    let src = r#"fn fold(x: &[u32], y: &[u32], passes: usize) -> u32 {
        let mut k = 0usize;
        let mut sum = 0u32;
        while k < passes invariant k <= passes decreases passes - k {
            if k < x.len() {
                let bound = k + 1;
                let mut i = 0usize;
                while i < bound invariant i <= bound decreases bound - i {
                    sum = sum +% x[i] *% y[i]; i += 1;
                }
            }
            k += 1;
        }
        sum
    }
    fn main() {}"#;
    let dir = common::Dir::new("nested-saved-limit");
    for mode in [Mode::Release, Mode::Checked] {
        let (c, id) = compile(src, mode);
        assert!(c
            .lines()
            .any(|l| l.trim_start().starts_with("if (") && l.contains(" <= v0->len && ")));
        let host = r#"
int main(void) {
    uint32_t a[] = {2,3,4}, b[] = {5,7,11};
    mk_slice_uint32_t x = {a,3}, y = {b,3};
    return CALL(&x, &y, 0) != 0 || CALL(&x, &y, 1) != 10 || CALL(&x, &y, 4) != 116;
}"#
        .replace("CALL", &format!("mk_fn{id}"));
        let program = format!("#define main package_main\n{c}\n#undef main\n{host}");
        fs::write(dir.path().join("nested.c"), program).unwrap();
        assert!(Command::new("cc")
            .current_dir(dir.path())
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "nested.c", "-o", "nested"])
            .status()
            .unwrap()
            .success());
        assert!(Command::new(dir.path().join("nested"))
            .status()
            .unwrap()
            .success());
    }
}

#[test]
fn changing_bounds_and_body_local_offsets_are_never_hoisted() {
    let window = WINDOW.replace("OFFSET", "3").replace("while end - pos", "let n = end; while n - pos");
    assert!(compile(&window, Mode::Checked).0.lines().any(|line| {
        line.trim_start().starts_with("if (") && line.contains(" <= v0->len")
    }));
    for source in [
        DOT.replace("while i < x.len()", "let mut n = x.len(); while i < n")
            .replace("sum = sum", "n = 0; sum = sum"),
        DOT.replace("while i < x.len()", "while i < x.len() - start"),
    ] {
        let c = compile(&source, Mode::Checked).0;
        assert!(!c
            .lines()
            .any(|l| l.trim_start().starts_with("if (") && l.contains(" <= v1->len")));
    }
    let offset = DOT
        .replace("while i < x.len()", "let n = x.len(); while i < n")
        .replace("sum = sum", "let step = i % 2; sum = sum")
        .replace("y[i]", "y[i + step]");
    let c = compile(&offset, Mode::Checked).0;
    assert!(c
        .lines()
        .any(|l| l.trim_start().starts_with("if (") && l.contains(" <= v0->len")));
    assert!(!c
        .lines()
        .any(|l| l.trim_start().starts_with("if (") && l.contains(" <= v1->len")));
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

const REVERSE: &str = r#"
fn fold(x: &[u32], y: &[u32], start: usize, end: usize) -> u32 uses io {
    let mut sum = 0u32;
    let mut i = end;
    while i > start invariant i <= end decreases i {
        i -= 1;
        sum = sum *% 3 +% x[i] *% y[i];
        print_str(".");
    }
    sum
}
fn main() {}
"#;

#[test]
fn predecrement_reduction_preserves_order_and_failed_extent_checks() {
    let dir = common::Dir::new("predecrement");
    let host = r#"
int main(int argc, char **argv) {
    (void)argc;
    uint32_t a[] = {2,3,4}, b[] = {5,7,11,13};
    mk_slice_uint32_t x = {a, 3}, y = {b, 4};
    uint64_t start = 0, end = 3;
    switch (argv[1][0]) {
        case 'p': start = 1; end = 2; break;
        case 'z': x.data = y.data = NULL; x.len = y.len = end = 0; break;
        case 'e': x.data = y.data = NULL; x.len = y.len = 0; start = end = UINT64_MAX; break;
        case 's': start = 3; end = 2; break;
        case 'x': x.len = y.len = 2; break;
        case 'y': y.len = 2; break;
    }
    printf("%u\n", (unsigned)CALL(&x, &y, start, end));
    return 0;
}"#;
    for mode in [Mode::Release, Mode::Checked] {
        let (c, id) = compile(REVERSE, mode);
        let guard = c
            .lines()
            .map(|l| l.trim().trim_end_matches(" {"))
            .find(|l| {
                l.starts_with("if (")
                    && l.contains(" <= v0->len && ")
                    && l.ends_with(" <= v1->len)")
            })
            .expect("countdown checks both extents once");
        let fast = c
            .split_once(guard)
            .unwrap()
            .1
            .split_once("else {")
            .unwrap()
            .0;
        assert!(!fast.contains("% (") && !fast.contains("mk_checked_fault"));
        for (name, unit) in [("fast", c.clone()), ("ordered", c.replace(guard, "if (0)"))] {
            let main = host.replace("CALL", &format!("mk_fn{id}"));
            fs::write(
                dir.path().join("unit.c"),
                format!("#define main package_main\n{unit}\n#undef main\n{main}"),
            )
            .unwrap();
            assert!(Command::new("cc")
                .current_dir(dir.path())
                .args([
                    "-O2",
                    "-std=c11",
                    "-fsanitize=undefined",
                    "-fno-sanitize-recover=all",
                    "unit.c",
                    "-o",
                    name
                ])
                .status()
                .unwrap()
                .success());
        }
        for (case, output) in [
            ("v", "...469\n"),
            ("p", ".21\n"),
            ("z", "0\n"),
            ("e", "0\n"),
            ("s", "0\n"),
            ("x", "...163\n"),
            ("y", "...253\n"),
        ] {
            let run = |exe| {
                Command::new(dir.path().join(exe))
                    .arg(case)
                    .output()
                    .unwrap()
            };
            let got = run("fast");
            assert_eq!(got, run("ordered"));
            if mode == Mode::Checked && matches!(case, "x" | "y") {
                let access = if case == "x" { "x[i]" } else { "y[i]" };
                let at = REVERSE.find(access).unwrap();
                let site = format!(".bounds.1 src/main.mkt:{at}..{}\n", at + access.len());
                assert_eq!(got.status.code(), Some(101));
                assert!(got.stdout.is_empty());
                assert!(
                    String::from_utf8_lossy(&got.stderr).ends_with(&site),
                    "{case}: {}",
                    String::from_utf8_lossy(&got.stderr)
                );
            } else {
                assert!(got.status.success() && got.stderr.is_empty());
                assert_eq!(got.stdout, output.as_bytes(), "{case}");
            }
        }
    }
}

#[test]
fn predecrement_requires_one_step_and_a_stable_cursor_on_every_iteration() {
    let guard = " <= v0->len && ";
    for spelling in ["i -= 1;", "i = i - 1;"] {
        assert!(
            compile(&REVERSE.replace("i -= 1;", spelling), Mode::Release)
                .0
                .contains(guard)
        );
    }
    let offset = REVERSE.replace("x[i]", "x[start + i]");
    assert!(compile(&offset, Mode::Checked)
        .0
        .contains("<= v0->len - v2)"));
    let borrow = format!(
        "fn reset(i: &mut usize) {{ i = 8; }}\n{}",
        REVERSE.replace("print_str", "reset(&mut i); print_str")
    );
    for source in [
        REVERSE.replace("i -= 1;", "i -= 2;"),
        REVERSE.replace("i > start", "i >= start"),
        REVERSE.replace("print_str", "i = end; print_str"),
        REVERSE.replace("print_str", "if i == 2 { i = end; } print_str"),
        REVERSE
            .replace("i -= 1;", "")
            .replace("print_str", "i -= 1; print_str"),
        borrow,
    ] {
        assert!(!compile(&source, Mode::Checked).0.contains(guard));
    }
}

const BRANCHED: &str = r#"
fn fold(a: &[u8], b: &mut [u8], end: usize, offset: usize) -> u64 {
    let mut i = 0usize;
    let mut sum = 0u64;
    while i < end invariant i <= end decreases end - i {
        if a[i] != 0 {
            let v = b[i + offset];
            sum = sum +% (v as u64);
        } else {
            b[i] = 7;
        }
        i += 1;
    }
    sum
}
fn main() {}"#;

#[test]
fn conditional_guards_preserve_selected_accesses_writes_and_fault_order() {
    let dir = common::Dir::new("conditionally-indexed");
    let guard = "if ((v3 <= v1->len && v2 <= v1->len - v3) && v2 <= v0->len && v2 <= v1->len)";
    let host = r#"
static uint8_t a[] = {0,1,0}, b[] = {11,12,13,14};
static void observe(void) { printf("b=%u,%u,%u,%u\n", b[0], b[1], b[2], b[3]); }
int main(int argc, char **argv) {
    (void)argc;
    mk_slice_uint8_t x = {a,3}, y = {b,4};
    uint64_t offset = 1, end = 3;
    atexit(observe);
    switch (argv[1][0]) {
        case 'a': y.data = a; y.len = 3; x.data = a; offset = 0; break;
        case 'p': y.len = 1; break;
        case 'o': offset = UINT64_MAX; break;
        case 'm': offset = UINT64_MAX; a[1] = 0; break;
        case 'z': end = 0; x.data = y.data = NULL; x.len = y.len = 0; break;
    }
    printf("sum=%llu\n", (unsigned long long)CALL(&x,&y,end,offset));
    return 0;
}"#;
    for mode in [Mode::Checked, Mode::Release] {
        let (generated, id) = compile(BRANCHED, mode);
        assert!(generated.contains(guard));
        let main = host.replace("CALL", &format!("mk_fn{id}"));
        for (name, unit) in [("fast", generated.clone()), ("ordered", generated.replace(guard, "if (0)"))] {
            fs::write(dir.path().join("conditional.c"), format!("#define main guest_main\n{unit}\n#undef main\n{main}")).unwrap();
            assert!(Command::new("cc").current_dir(dir.path()).args([
                "-O2", "-std=c11", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                "conditional.c", "-o", name,
            ]).status().unwrap().success());
        }
        for (case, checked_code, expected) in [
            ("v",0,"sum=13\nb=7,12,7,14\n"),
            ("a",0,"sum=1\nb=11,12,13,14\n"),
            ("p",101,"b=7,12,13,14\n"),
            ("o",102,"b=7,12,13,14\n"),
            ("m",0,"sum=0\nb=7,7,7,14\n"),
            ("z",0,"sum=0\nb=11,12,13,14\n"),
        ] {
            let run = |name: &str| Command::new(dir.path().join(name)).arg(case).output().unwrap();
            let got = run("fast");
            assert_eq!(got, run("ordered"), "{mode:?} {case}");
            if mode == Mode::Checked || checked_code == 0 {
                assert_eq!(got.status.code(), Some(checked_code), "{case}");
                assert_eq!(got.stdout, expected.as_bytes());
                if checked_code != 0 {
                    let (class, expr) = if checked_code == 101 { ("bounds","b[i + offset]") } else { ("overflow","i + offset") };
                    let at = BRANCHED.find(expr).unwrap();
                    assert!(String::from_utf8_lossy(&got.stderr).ends_with(&format!(".{class}.1 src/main.mkt:{at}..{}\n", at + expr.len())));
                }
            }
        }
    }
}

#[test]
fn branch_joins_drop_affine_temporaries_and_bound_the_versioned_body() {
    let source = r#"
fn fold(a: &[u8], end: usize, offset: usize, n: usize, flip: bool) -> u64 {
    let mut i = 0usize;
    let mut sum = 0u64;
    while i < end invariant i <= end decreases end - i {
        let mut j = i + offset;
        if flip { j = n; }
        sum = sum +% (a[i] as u64) +% (a[j] as u64);
        i += 1;
    }
    sum
}
fn main() {}"#;
    let guard = "if (v1 <= v0->len)";
    for branch in ["if flip { j = n; }", "match flip { true => { j = n; }, false => {} };"] {
        let src = source.replace("if flip { j = n; }", branch);
        let (c, _) = compile(&src, Mode::Checked);
        assert!(c.contains(guard));
        assert!(!c.contains("<= v0->len - v2"));
        let direct = c.split_once(guard).unwrap().1;
        // One bounds site remains in the fast body, both stay in the fallback.
        assert_eq!(direct.matches(", 101);").count(), 3);
    }
    let loan = format!("fn reset(i: &mut usize) {{ i = 0; }}\n{}", source.replace("j = n;", "reset(&mut i); j = n;"));
    for changed in [
        loan,
        source.replace("j = n;", "i = n;"),
        source.replace("j = n;", "if flip { j = n; }"),
        source.replace("j = n;", "while j < n invariant j <= n decreases n - j { j += 1; }"),
        source.replace("j = n;", &"j = n; ".repeat(82)),
        source.replace("i += 1;", "i += 2;"),
    ] {
        assert!(!compile(&changed, Mode::Checked).0.contains(guard));
    }
}
