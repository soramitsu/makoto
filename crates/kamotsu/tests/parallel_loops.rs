//! Independent-store scheduling through ordinary Makoto source and both C modes.
mod common;

use makoto_cgen::{emit_c, Mode};
use makoto_front::{check_package, Options};
use std::process::{Command, Output};

const MAP: &str = r#"
fn transform(out: &mut [u16], input: &[u16], offset: usize, start: usize, end: usize, scalar: u16) -> usize {
    let mut i = start;
    while i < end
        invariant start <= i <= end
        decreases end - i
    {
        out[i + offset] = input[i] *% scalar;
        i += 1;
    }
    i
}
fn main() {}
"#;

fn emit(source: &str, mode: Mode) -> (String, u32) {
    let program = check_package(
        &[("src/main.mkt", source.as_bytes())],
        &Options {
            package: "schedule".into(),
            granted: None,
        },
    )
    .expect("input must reach codegen")
    .program;
    let id = program
        .fns
        .iter()
        .position(|f| f.name.name == "transform")
        .unwrap();
    (emit_c(&program, mode).unwrap(), id as u32)
}

#[test]
fn accepts_only_independent_total_loop_bodies() {
    for mode in [Mode::Checked, Mode::Release] {
        for (expr, symbol) in [
            ("input[i]", "copy"),
            ("scalar", "fill"),
            ("input[i] +% scalar", "map"),
            ("input[i] -% scalar", "map"),
            ("input[i] *% scalar", "map"),
            ("scalar ^ input[i]", "map"),
            ("input[i] & scalar", "map"),
            ("input[i] | scalar", "map"),
            ("!input[i]", "map"),
            ("!(input[i] ^ scalar)", "map"),
        ] {
            for bits in [8, 16, 32, 64] {
                let source = MAP
                    .replace("input[i] *% scalar", expr)
                    .replace("u16", &format!("u{bits}"));
                let c = emit(&source, mode).0;
                assert!(
                    c.contains(&format!("&& mk_bulk_{symbol}{bits}")),
                    "{bits} {expr}"
                );
            }
        }
    }
    for (old, new) in [
        ("i += 1", "i += 2"),
        ("i < end", "i <= end"),
        ("input[i] *% scalar", "input[i] * scalar"),
        ("input[i] *% scalar", "input[i] >> 16"),
        ("input[i]", "input[end - i]"),
        ("out[i + offset]", "out[offset]"),
        ("i += 1;", "out[0] = 5; i += 1;"),
        ("i += 1;", "let extra = end / (end - i - 1); i += 1;"),
    ] {
        assert!(
            !emit(&MAP.replace(old, new), Mode::Checked)
                .0
                .contains("&& mk_bulk_"),
            "{new}"
        );
    }
}

fn compile(source: &str) -> common::Dir {
    let dir = common::Dir::new("parallel-loop");
    std::fs::write(dir.path().join("program.c"), source).unwrap();
    let cc = Command::new("cc")
        .current_dir(dir.path())
        .args([
            "-std=c11",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fno-strict-aliasing",
            "-fno-builtin",
            "program.c",
            "-o",
            "program",
        ])
        .output()
        .unwrap();
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    dir
}

fn run(dir: &common::Dir, arg: &str) -> Output {
    Command::new(dir.path().join("program"))
        .arg(arg)
        .output()
        .unwrap()
}

fn unroll_hints(c: &str) -> usize {
    c.lines().filter(|line| line.trim() == "MK_UNROLL_LOOP").count()
}

fn inlines_checksum(c: &str, id: u32) -> bool {
    c.contains(&format!("static inline __attribute__((always_inline)) uint8_t mk_fn{id}("))
}

const CHECKSUM: &str = r#"
fn transform(start: usize, end: usize, seed: u8) -> u8
    requires start <= end
{
    let mut acc = seed;
    let mut i = start;
    while i < end invariant i <= end decreases end - i {
        acc = (acc *% 3) +% (i as% u8);
        i += 1;
    }
    acc
}
fn main() -> u8 {
    let first = transform(1025, 1031, 7);
    transform(8, 12, first)
}
"#;

#[test]
fn fixed_array_fields_and_literal_aliases_use_direct_subscripts() {
    let source = r#"
        struct Buffer { bytes: [u8; 3] }
        fn transform(b: &mut Buffer, i: usize) -> u8 requires i < 3 {
            let literal = 2usize;
            let lane = literal;
            b.bytes[lane] = b.bytes[i];
            b.bytes[2]
        }
        fn main() -> u8 {
            let mut b = Buffer { bytes: [5, 9, 11] };
            transform(&mut b, 1)
        }
    "#;
    let (release, _) = emit(source, Mode::Release);
    assert_eq!(release.matches(".f0.data[2]").count(), 2);
    assert_eq!(release.matches("% UINT64_C(3)").count(), 1);
    assert_eq!(run(&compile(&release), "").status.code(), Some(9));
    let (checked, _) = emit(source, Mode::Checked);
    assert_eq!(checked.matches(".f0.data[2]").count(), 2);
    assert_eq!(checked.lines().filter(|l| l.contains("mk_checked_fault(") && l.ends_with(", 101);")).count(), 1);
    assert_eq!(run(&compile(&checked), "").status.code(), Some(9));
}

#[test]
fn automatic_unroll_specializes_short_literal_ranges_only_in_release() {
    let expected = (1025u32..1031).chain(8..12)
        .fold(7u8, |acc, i| acc.wrapping_mul(3).wrapping_add(i as u8));
    for mode in [Mode::Release, Mode::Checked] {
        let (c, id) = emit(CHECKSUM, mode);
        assert_eq!(unroll_hints(&c), usize::from(mode == Mode::Release));
        assert_eq!(inlines_checksum(&c, id), mode == Mode::Release);
        assert_eq!(run(&compile(&c), "").status.code(), Some(i32::from(expected)));
    }
}

#[test]
fn automatic_unroll_resolves_immutable_literal_aliases_at_calls() {
    let replace_call = |bindings: &str| CHECKSUM.replace(
        "transform(8, 12, first)",
        &format!("{bindings} transform(lo, hi, first)"),
    );
    let constant = replace_call("let lo = 8usize; let stop = 12usize; let hi = stop;");
    let (c, id) = emit(&constant, Mode::Release);
    assert_eq!(unroll_hints(&c), 1);
    assert!(inlines_checksum(&c, id));
    let baseline = emit(CHECKSUM, Mode::Release).0;
    let expected = run(&compile(&baseline), "").status.code();
    assert_eq!(run(&compile(&c), "").status.code(), expected);

    for bindings in [
        "let lo = 8usize; let runtime = first as usize; let hi = runtime;",
        "let lo = 8usize; let hi = if first < 15 { 12usize } else { 13usize };",
        "let lo = 8usize; let mut stop = 12usize; stop += 1; let hi = stop;",
        "let lo = 8usize; let mut stop = 12usize; update(&mut stop); let hi = stop;",
    ] {
        let source = format!("fn update(x: &mut usize) {{ x += 1; }}\n{}", replace_call(bindings));
        let (c, id) = emit(&source, Mode::Release);
        assert_eq!(unroll_hints(&c), 0, "{bindings}");
        assert!(!inlines_checksum(&c, id), "{bindings}");
    }
}

#[test]
fn automatic_unroll_declines_open_or_unbounded_call_sites() {
    let mutates_counter = CHECKSUM.replace("i += 1;", "bump(&mut i); i += 1;");
    for source in [
        CHECKSUM.replace("fn transform", "pub fn transform"),
        CHECKSUM.replace("transform(8, 12, first)",
                         "if first > 8 { transform(8, first as usize, first) } else { transform(8, 12, first) }"),
        CHECKSUM.replace("1025, 1031", "1025, 1090"),
        CHECKSUM.replace("i += 1;", "i += 2;"),
        format!("fn bump(x: &mut usize) {{ x += 1; }}\n{mutates_counter}"),
        // Three individually small ranges, exceeding the total expansion budget.
        CHECKSUM.replace("let first = transform(1025, 1031, 7);",
                         "let seed = transform(0, 64, 7); let first = transform(0, 64, seed);"),
    ] {
        let (c, id) = emit(&source, Mode::Release);
        assert_eq!(unroll_hints(&c), 0, "{source}");
        assert!(!inlines_checksum(&c, id), "{source}");
    }
}

const LITERAL_CHECKSUM: &str = r#"
pub fn transform(seed: u8) -> u8 {
    let mut acc = seed;
    let mut i = 2u8;
    while i < 5 invariant i <= 5 decreases 5 - i {
        acc = (acc *% 3) +% i;
        i += 1;
    }
    acc
}
fn main() -> u8 { transform(7) }
"#;

#[test]
fn automatic_unroll_hints_small_literal_loops_without_forcing_inlining() {
    let expected = (2..5).fold(7u8, |acc, i| acc.wrapping_mul(3).wrapping_add(i));
    for mode in [Mode::Release, Mode::Checked] {
        let (c, id) = emit(LITERAL_CHECKSUM, mode);
        assert_eq!(unroll_hints(&c), usize::from(mode == Mode::Release));
        assert!(!inlines_checksum(&c, id));
        assert_eq!(run(&compile(&c), "").status.code(), Some(i32::from(expected)));
    }

    let unused = LITERAL_CHECKSUM.replace("pub fn transform", "fn transform")
        .replace("fn main() -> u8 { transform(7) }", "fn main() {}");
    assert_eq!(unroll_hints(&emit(&unused, Mode::Release).0), 1);
    let update = "acc = (acc *% 3) +% i;";
    for source in [
        LITERAL_CHECKSUM.replace("5", "80"),
        LITERAL_CHECKSUM.replace(update, &update.repeat(10)),
        LITERAL_CHECKSUM.replace(update, "let mut j = 0u8; while j < 2 invariant j <= 2 decreases 2 - j { acc = acc +% j; j += 1; }"),
    ] {
        assert_eq!(unroll_hints(&emit(&source, Mode::Release).0), 0, "{source}");
    }
}

const HOST: &str = r#"
static uint16_t dest[10];
static void dump(void) {
    for (size_t i = 0; i < 10; i++) printf("%u ", (unsigned)dest[i]);
}
int main(int argc, char **argv) {
    (void)argc;
    uint16_t src[] = {65535, 4097, 2, 32769, 4, 5, 6, 7};
    for (size_t k = 0; k < 10; k++) dest[k] = (uint16_t)(k + 1);
    mk_slice_uint16_t d = {dest, 10}, s = {src, 8};
    size_t start = 1, end = 8, offset = 2;
    switch (argv[1][0]) {
    case 'd': d.len = 5; break;
    case 's': s.len = 4; break;
    case 'o': offset = SIZE_MAX - 1; start = 2; break;
    case 'e': start = 12; end = 11; break;
    case 'z': d.data = NULL; s.data = NULL; d.len = s.len = end = start = 0; break;
    case 'a': s.data = dest; break;
    case 'r': s.data = dest + 2; offset = 0; break;
    case 'i': s.data = dest; offset = 0; break;
    }
    if (atexit(dump) != 0) abort();
    printf("index=%llu ", (unsigned long long)TRANSFORM(&d, &s, offset, start, end, 65001));
    return 0;
}
"#;

#[test]
fn native_results_fault_sites_and_partial_writes_match_sequential_execution() {
    compare_with_scalar(MAP);
}

#[test]
fn integer_complement_maps_preserve_lane_width_and_order() {
    // Narrow the complement before the shift. The signed and unsigned
    // versions must respectively extend the sign bit and fill with zero.
    for ty in ["u16", "i16"] {
        let source = MAP.replace("u16", ty).replace(
            "input[i] *% scalar",
            "(!input[i] >> 3) ^ !(input[i] & scalar)",
        );
        compare_with_scalar(&source);
    }
    // Arithmetic negation can overflow, and logical negation has no integer lanes.
    let neg = MAP
        .replace("u16", "i16")
        .replace("input[i] *% scalar", "-input[i]");
    let logical = MAP
        .replace("u16", "bool")
        .replace("input[i] *% scalar", "!input[i]");
    for source in [neg, logical] {
        assert!(!emit(&source, Mode::Checked).0.contains("&& mk_bulk_map"));
    }
}

fn compare_with_scalar(map: &str) {
    // The additional total computation after the increment changes no result,
    // span or site of an earlier bounds check or overflow.
    let scalar = map.replace("i += 1;", "i += 1; let extra = i / 1;");
    for mode in [Mode::Checked, Mode::Release] {
        let binaries: Vec<_> = [map, &scalar]
            .into_iter()
            .map(|s| {
                let (c, id) = emit(s, mode);
                assert_eq!(c.contains("&& mk_bulk_map"), s == map);
                compile(&format!(
                    "#define main package_main\n{c}\n#undef main\n{}",
                    HOST.replace("TRANSFORM", &format!("mk_fn{id}"))
                ))
            })
            .collect();
        let cases = if mode == Mode::Checked {
            "nedsoriza"
        } else {
            "neriza"
        };
        for arg in cases.chars() {
            let fast = run(&binaries[0], &arg.to_string());
            let slow = run(&binaries[1], &arg.to_string());
            let expected = match arg {
                'd' | 's' => 101,
                'o' => 102,
                _ => 0,
            };
            assert_eq!(fast.status.code(), Some(expected), "{arg}");
            assert_eq!(fast.status.code(), slow.status.code(), "{arg}");
            assert_eq!(fast.stderr, slow.stderr, "{arg}");
            assert_eq!(fast.stdout, slow.stdout, "{arg}");
        }
    }
}

#[test]
fn checked_maps_guard_each_invariant_shift_and_preserve_scalar_faults() {
    let source = MAP
        .replace("scalar: u16", "first: u32, second: u32")
        .replace(
            "input[i] *% scalar",
            "((input[i] >> first) <<% second) >> first",
        );
    let scalar = source.replace("i += 1;", "i += 1; let extra = i / 1;");
    let host = r#"
static uint16_t dest[3] = {7,7,7};
static void dump(void) {
    for (size_t i = 0; i < 3; ++i) printf("%u ", (unsigned)dest[i]);
}
int main(int argc, char **argv) {
    (void)argc;
    uint16_t in[] = {48,32,16};
    mk_slice_uint16_t d = {dest, 3}, s = {in, 3};
    uint32_t first = 1, second = 1;
    size_t end = 3;
    switch (argv[1][0]) {
    case 'm': first = 0; second = 15; break;
    case 'a': first = 16; break;
    case 'b': second = 16; break;
    case 'h': second = UINT32_MAX; break;
    case 'o': first = second = 16; break;
    case 's': s.len = 0; second = 16; break;
    case 'p': s.len = 1; break;
    case 'z': end = 0; d.data = s.data = NULL; first = second = 16; break;
    }
    if (atexit(dump) != 0) abort();
    (void)TRANSFORM(&d, &s, 0, 0, end, first, second);
    return 0;
}
"#;
    let [(fast, id), (slow, scalar_id)] = [&source, &scalar].map(|s| emit(s, Mode::Checked));
    let call = fast
        .lines()
        .find(|line| line.contains("&& mk_bulk_map16_"))
        .unwrap();
    assert_eq!(call.matches(" < 16U").count(), 2, "{call}");
    assert!(!slow.contains("&& mk_bulk_"));
    let [fast, slow] = [(fast, id), (slow, scalar_id)].map(|(code, id)| {
        compile(&format!(
            "#define main package_main\n{code}\n#undef main\n{}",
            host.replace("TRANSFORM", &format!("mk_fn{id}"))
        ))
    });
    for case in ["v", "m", "a", "b", "h", "o", "s", "p", "z"] {
        let expected = match case {
            "a" | "b" | "h" | "o" => 104,
            "s" | "p" => 101,
            _ => 0,
        };
        let actual = run(&fast, case);
        let reference = run(&slow, case);
        assert_eq!(actual.status.code(), Some(expected), "{case}");
        assert_eq!(actual.status.code(), reference.status.code(), "{case}");
        assert_eq!(actual.stderr, reference.stderr, "{case}");
        assert_eq!(actual.stdout, reference.stdout, "{case}");
        if case == "p" {
            assert_eq!(actual.stdout, b"24 7 7 ");
        }
    }
}

#[test]
fn checked_shift_maps_require_total_operations_and_invariant_counts() {
    for (word, expression, eligible) in [
        ("u32", "input[i] >> scalar", true),
        ("u32", "input[i] <<% scalar", true),
        ("i32", "input[i] <<% scalar", true),
        ("i32", "input[i] >> scalar", true),
        ("u32", "input[i] << scalar", false),
        ("u32", "input[i] >> input[i]", false),
        ("u32", "input[i] <<% (input[i] & scalar)", false),
    ] {
        let source = MAP
            .replace("input[i] *% scalar", expression)
            .replace("u16", word)
            .replace(&format!("scalar: {word}"), "scalar: u32");
        assert_eq!(
            emit(&source, Mode::Checked).0.contains("&& mk_bulk_map32_"),
            eligible,
            "{word} {expression}"
        );
    }
}

#[test]
fn signed_shift_maps_match_scalar_results_and_faults() {
    let host = r#"
int main(int argc, char **argv) {
    (void)argc;
    WORD input[] = {0, 1, (WORD)(MAX / 2), (WORD)(MAX / 2 + 1), (WORD)(MAX - 1), MAX};
    WORD out[6] = {0};
    SLICE d = {out, 6}, s = {input, 6};
    uint32_t k = (uint32_t)strtoul(argv[1], NULL, 10);
    TRANSFORM(&d, &s, 0, 0, 6, k);
    for (size_t i = 0; i < 6; ++i) printf("%llu ", (unsigned long long)out[i]);
    return 0;
}
"#;
    for width in [8, 16, 32, 64] {
        let source = MAP
            .replace("u16", &format!("i{width}"))
            .replace(&format!("scalar: i{width}"), "scalar: u32")
            .replace("input[i] *% scalar", "input[i] >> scalar");
        let scalar = source.replace("i += 1;", "i += 1; let extra = i / 1;");
        for mode in [Mode::Checked, Mode::Release] {
            let [fast, slow] = [&source, &scalar].map(|src| {
                let (code, id) = emit(src, mode);
                assert_eq!(code.contains("&& mk_bulk_map"), src == &source);
                let driver = host
                    .replace("SLICE", &format!("mk_slice_uint{width}_t"))
                    .replace("WORD", &format!("uint{width}_t"))
                    .replace("MAX", &format!("UINT{width}_MAX"))
                    .replace("TRANSFORM", &format!("mk_fn{id}"));
                compile(&format!(
                    "#define main package_main\n{code}\n#undef main\n{driver}"
                ))
            });
            for k in [0, 1, width - 1, width, width + 1, u32::MAX] {
                let a = run(&fast, &k.to_string());
                let b = run(&slow, &k.to_string());
                let expected = if mode == Mode::Checked && k >= width {
                    104
                } else {
                    0
                };
                assert_eq!(a.status.code(), Some(expected), "i{width} >> {k}");
                assert_eq!(a.status, b.status);
                assert_eq!(a.stdout, b.stdout);
                assert_eq!(a.stderr, b.stderr);
            }
        }
    }
}

#[test]
fn signed_shift_dispatch_preserves_every_word() {
    let expression = (0..16).fold("input[i]".to_owned(), |term, _| {
        format!("({term} >> scalar)")
    });
    let source = MAP
        .replace("u16", "i32")
        .replace("scalar: i32", "scalar: u32")
        .replace("input[i] *% scalar", &expression);
    let (code, id) = emit(&source, Mode::Release);
    let call = "dispatch_apply_f(chunks,";
    assert!(code.contains(call));
    let observed = code.replace(call, "dispatches++; dispatch_apply_f(chunks,");
    let host = r#"
static uint32_t words[65535], out[65535];
int main(void) {
    for (size_t i = 0; i < 65535; ++i) words[i] = (uint32_t)i * UINT32_C(2654435761);
    mk_slice_uint32_t d = {out, 65535}, s = {words, 65535};
    TRANSFORM(&d, &s, 0, 0, 65535, 1);
    if (dispatches != EXPECT_DISPATCH) return 1;
    for (size_t i = 0; i < 65535; ++i) {
        uint32_t fill = (words[i] >> 31) ? UINT32_C(0xffff0000) : 0;
        if (out[i] != (fill | (words[i] >> 16))) return 2;
    }
    return 0;
}
"#
    .replace("TRANSFORM", &format!("mk_fn{id}"))
    .replace(
        "EXPECT_DISPATCH",
        if cfg!(target_vendor = "apple") {
            "1"
        } else {
            "0"
        },
    );
    let program = compile(&format!(
        "static unsigned dispatches;\n#define main package_main\n{observed}\n#undef main\n{host}"
    ));
    assert!(run(&program, "").status.success());
}

#[test]
fn len_head_and_in_place_vectorized_map() {
    let source = r#"
fn transform(out: &mut [u32], start: usize, mask: u32) {
    let mut i = start;
    while i < out.len()
        invariant i <= out.len()
        decreases out.len() - i
    {
        out[i] = out[i] ^ mask;
        i = i + 1;
    }
}
fn main() {}
"#;
    let (c, id) = emit(source, Mode::Checked);
    assert!(c.contains("&& mk_bulk_map32_"));
    let host = r#"
int main(void) {
    const size_t lengths[] = {0, 1, 2, 4095, 4096, 4097, 65535};
    for (size_t t = 0; t < sizeof(lengths) / sizeof(lengths[0]); t++) {
        size_t n = lengths[t];
        uint32_t *p = malloc((n + 1) * sizeof(*p));
        if (!p) return 1;
        for (size_t i = 0; i <= n; i++) p[i] = (uint32_t)i;
        mk_slice_uint32_t d = {p, n};
        TRANSFORM(&d, 1, UINT32_C(0xaf436c59));
        for (size_t i = 0; i <= n; i++) {
            uint32_t mask = i > 0 && i < n ? UINT32_C(0xaf436c59) : 0;
            if (p[i] != ((uint32_t)i ^ mask)) return 2;
        }
        free(p);
    }
    return 0;
}
"#;
    let c = format!(
        "#define main package_main\n{c}\n#undef main\n{}",
        host.replace("TRANSFORM", &format!("mk_fn{id}"))
    );
    assert!(run(&compile(&c), "").status.success());
}

#[test]
fn multi_input_maps_guard_every_read_and_preserve_ordered_faults() {
    let source = r#"
fn transform(data: &mut [u16], dst: usize, a: usize, b: usize, end: usize) {
    let mut i = 0usize;
    while i < end invariant i <= end decreases end - i {
        let left = data[i + a] ^ 255;
        data[i + dst] = left +% data[i + b];
        i += 1;
    }
}
fn main() {}
"#;
    let host = r#"
static uint16_t data[16];
static void dump(void) {
    for (size_t i = 0; i < 4; ++i) printf("%u ", (unsigned)data[i]);
}
int main(int argc, char **argv) {
    mk_slice_uint16_t s = {data, 16};
    if (argc > 1) {
        atexit(dump);
        TRANSFORM(&s, 0, 4, argv[1][0] == 'b' ? 14 : SIZE_MAX, 4);
        return 3;
    }
    for (size_t dst = 0; dst <= 8; ++dst)
    for (size_t a = 0; a <= 8; ++a)
    for (size_t b = 0; b <= 8; ++b)
    for (size_t n = 0; n <= 8; ++n) {
        uint16_t ref[16];
        for (size_t i = 0; i < 16; ++i) ref[i] = data[i] = (uint16_t)(65000 + 27*i);
        for (size_t i = 0; i < n; ++i)
            ref[dst+i] = (uint16_t)((ref[a+i] ^ 255) + ref[b+i]);
        chunks = 0;
        TRANSFORM(&s, dst, a, b, n);
        for (size_t i = 0; i < 16; ++i) if (data[i] != ref[i]) return 1;
        size_t da = dst > a ? dst-a : a-dst, db = dst > b ? dst-b : b-dst;
        if (chunks != (size_t)(n && (!da || da >= n) && (!db || db >= n))) return 2;
    }
    return 0;
}
"#;
    for mode in [Mode::Checked, Mode::Release] {
        let (code, id) = emit(source, mode);
        assert!(code.contains("&& mk_bulk_map16_"));
        let mut counted = String::from("static unsigned chunks;\n#define main package_main\n");
        for line in code.lines() {
            counted.push_str(line);
            counted.push('\n');
            if line.starts_with("static void mk_bulk_map16_") && line.contains("_chunk(") {
                counted.push_str("    ++chunks;\n");
            }
        }
        counted.push_str("#undef main\n");
        counted.push_str(&host.replace("TRANSFORM", &format!("mk_fn{id}")));
        let bin = compile(&counted);
        assert!(Command::new(bin.path().join("program"))
            .status()
            .unwrap()
            .success());
        if mode == Mode::Checked {
            for (arg, committed) in [("bounds", "255 255 0 0 "), ("oversize", "0 0 0 0 ")] {
                let fault = run(&bin, arg);
                assert_eq!(fault.status.code(), Some(101));
                assert!(String::from_utf8_lossy(&fault.stderr).contains(".bounds."));
                assert_eq!(fault.stdout, committed.as_bytes());
            }
        }
    }
}

#[test]
fn expensive_map_dispatch_and_portable_kernel_agree_at_chunk_boundaries() {
    let source = include_str!("../../../examples/norito/benchmark/map.mkt")
        .replace("fn mix", "fn transform");
    // The two read-only slices overlap by n-1 words. The third input is the
    // destination itself. Neither form of aliasing creates a dependency.
    let three_inputs = source
        .replace("seed: u64", "other: &[u64], seed: u64")
        .replace(
            "out.len() == input.len()",
            "out.len() == input.len() && out.len() == other.len()",
        )
        .replace(
            "input[i] ^ seed",
            "((input[i] ^ seed) +% other[i]) ^ out[i]",
        );
    // All slices obey the language profile's 65535-element upper bound.
    let host = r#"
static WORD sample(size_t i) { return (WORD)(i * UINT64_C(0xc2f0d4ce3205b760)); }
int main(void) {
    const size_t ops = THREE_INPUTS ? 35 : 33;
    const size_t threshold = 4 * ((131072 + ops - 1) / ops);
    // Exercise every scalar tail both before and after a full batch.
    const size_t large[] = {threshold - 1, threshold, threshold + 1, 65535};
    for (size_t k = 0; k < 18 + sizeof(large) / sizeof(large[0]); k++) {
        size_t n = k < 18 ? k : large[k - 18];
        WORD *in = malloc((n + 1) * sizeof(*in)), *out = calloc(n + 1, sizeof(*out));
        if (!in || !out) return 1;
        for (size_t i = 0; i <= n; i++) in[i] = sample(i);
        mk_slice_WORD source = {in, n}, dest = {out, n};
        dispatches = 0;
#if THREE_INPUTS
        for (size_t i = 0; i < n; i++) out[i] = (WORD)(17 * i + k);
        mk_slice_WORD other = {in + 1, n};
        TRANSFORM(&dest, &source, &other, 43);
#else
        TRANSFORM(&dest, &source, 43);
#endif
        if (dispatches != (SCHEDULE && n >= threshold)) return 4;
        for (size_t i = 0; i < n; i++) {
            if (in[i] != sample(i)) return 5;
            uint64_t x = sample(i) ^ 43;
#if THREE_INPUTS
            x = (x + sample(i + 1)) ^ (17 * i + k);
#endif
            for (size_t step = 0; step < 4; step++) {
                x = (WORD)((x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9));
                x = (WORD)((x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb));
                x ^= x >> 31;
            }
            if (out[i] != x) return 2;
        }
        if (out[n] != 0 || in[n] != sample(n)) return 3;
        free(in); free(out);
    }
    return 0;
}
"#;
    let narrow = |s: &str| {
        s.replace("u64", "u8")
            .replace("0xbf58476d1ce4e5b9", "0xb9")
            .replace("0x94d049bb133111eb", "0xeb")
            .replace(">> 30", ">> 3")
            .replace(">> 27", ">> 5")
            .replace(">> 31", ">> 2")
    };
    let wide = host.replace("WORD", "uint64_t");
    let byte = narrow(host).replace("WORD", "uint8_t");
    let batch = "for (; count - i >= 8; i += 8)";
    let cheap = MAP.replace("u16", "u64");
    assert!(!emit(&cheap, Mode::Checked).0.contains(batch));
    for (src, host, multi, batched, mode) in [
        (&source, &wide, 0, true, Mode::Checked),
        (&narrow(&source), &byte, 0, false, Mode::Checked),
        (&three_inputs, &wide, 1, true, Mode::Checked),
        (&three_inputs, &wide, 1, true, Mode::Release),
    ] {
        let (code, id) = emit(src, mode);
        assert!(code.contains("dispatch_apply_f(chunks,"));
        assert_eq!(code.contains(batch), batched);
        let code = code.replace(
            "dispatch_apply_f(chunks,",
            "dispatches++; dispatch_apply_f(chunks,",
        );
        for portable in [false, true] {
            // Exercise the scalar tail over the whole range without dispatch.
            let code = if portable {
                code.replace("#if defined(__APPLE__)", "#if 0")
                    .replace("#if defined(__aarch64__) || defined(__arm64__)", "#if 0")
            } else {
                code.clone()
            };
            let expect_native = cfg!(target_vendor = "apple") && !portable;
            let host = host
                .replace("TRANSFORM", &format!("mk_fn{id}"))
                .replace("SCHEDULE", if expect_native { "1" } else { "0" });
            let c = format!("static unsigned dispatches;\n#define main package_main\n{code}\n#undef main\n#define THREE_INPUTS {multi}\n{host}");
            let status = run(&compile(&c), "").status;
            assert!(status.success(), "status {status}");
        }
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn closed_recipe_retains_and_runs_the_dispatch_import() {
    let dir = common::Dir::new("parallel-recipe");
    let source_dir = dir.path().join("src");
    std::fs::create_dir(&source_dir).unwrap();
    std::fs::write(dir.path().join("Kamotsu.toml"), include_str!("fixtures/checked-map/Kamotsu.toml")).unwrap();
    let entry = r#"
fn main() -> u8 {
    let input = [1u64; 65535];
    let mut out = [0u64; 65535];
    mix(&mut out, &input, 3);
    if out[0] == 7537781398004257750u64 && out[65534] == 7537781398004257750u64 { 0 } else { 1 }
}
"#;
    let source = include_str!("../../../examples/norito/benchmark/map.mkt")
        .replace("fn main() {}", entry);
    std::fs::write(source_dir.join("main.mkt"), source).unwrap();
    let built = common::kamotsu(dir.path(), &["build"]);
    assert_eq!(built.code, 0, "{}", built.summary());
    let artifact = dir.path().join("target/debug/checked-map");
    let imports = Command::new("/usr/bin/xcrun")
        .args(["dyld_info", "-imports"])
        .arg(&artifact)
        .output()
        .unwrap();
    assert!(
        imports.status.success(),
        "{}",
        String::from_utf8_lossy(&imports.stderr)
    );
    assert!(String::from_utf8_lossy(&imports.stdout).contains("_dispatch_apply_f"));
    let signed = Command::new("/usr/bin/codesign")
        .arg("--verify")
        .arg(&artifact)
        .status()
        .unwrap();
    assert!(signed.success());
    assert!(Command::new(artifact).status().unwrap().success());
}

#[test]
fn release_maps_use_discharged_arithmetic_obligations() {
    for op in [
        "input[i] + scalar",
        "input[i] - scalar",
        "input[i] * scalar",
        "input[i] << 2",
    ] {
        for word in ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64"] {
            let source = MAP.replace("input[i] *% scalar", op).replace("u16", word);
            assert!(
                !emit(&source, Mode::Checked).0.contains("&& mk_bulk_"),
                "{word} {op}"
            );
            assert!(
                emit(&source, Mode::Release).0.contains("&& mk_bulk_map"),
                "{word} {op}"
            );
        }
    }
    let ordinary = include_str!("../../../examples/norito/benchmark/map.mkt")
        .replace("fn mix", "fn transform")
        .replace("*%", "*");
    assert!(!emit(&ordinary, Mode::Checked)
        .0
        .contains("dispatch_apply_f(chunks,"));
    assert!(emit(&ordinary, Mode::Release)
        .0
        .contains("dispatch_apply_f(chunks,"));

    let source = include_str!("fixtures/checked-map/src/main.mkt");
    let host = r#"
static uint16_t out[4] = {0, 0, 0, 0};
static void dump(void) {
    for (size_t i = 0; i < 4; i++) printf("%u ", (unsigned)out[i]);
}
int main(int argc, char **argv) {
    (void)argc;
    uint16_t in[] = {9,65534,1,7};
    if (argv[1][0] == 'f') in[2] = 65535;
    mk_slice_uint16_t d = {out, 4}, s = {in, 4};
    if (atexit(dump) != 0) abort();
    TRANSFORM(&d,&s);
    return 0;
}
"#;
    for mode in [Mode::Checked, Mode::Release] {
        let (code, id) = emit(source, mode);
        assert_eq!(code.contains("&& mk_bulk_map16_"), mode == Mode::Release);
        let c = format!(
            "#define main package_main\n{code}\n#undef main\n{}",
            host.replace("TRANSFORM", &format!("mk_fn{id}"))
        );
        let bin = compile(&c);
        let normal = run(&bin, "valid");
        assert!(normal.status.success());
        assert_eq!(normal.stdout, b"10 65535 2 8 ");
        let invalid = run(&bin, "fault");
        if mode == Mode::Checked {
            assert_eq!(invalid.status.code(), Some(102));
            assert!(String::from_utf8(invalid.stderr)
                .unwrap()
                .contains(".overflow.1"));
            assert_eq!(invalid.stdout, b"10 65535 0 0 ");
        } else {
            // Release arithmetic uses total unsigned carriers even off-domain.
            assert!(invalid.status.success());
            assert_eq!(invalid.stdout, b"10 65535 0 8 ");
        }
    }
}
