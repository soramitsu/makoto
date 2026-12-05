//! Exercise CRC loop specialization and slice loans through the checked native backend.
mod common;

use std::process::{Command, Output};

use makoto_cgen::{emit_c, Mode};
use makoto_core::Program;
use makoto_front::{check_package, Options};

fn checksum_source() -> &'static str {
    static SOURCE: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    SOURCE.get_or_init(|| {
        let spec = include_str!("../../../libraries/norito/src/frame.spec.mkt");
        let frame = include_str!("../../../libraries/norito/src/frame.mkt");
        let model =
            &spec[spec.find("const CRC_NIBBLE").unwrap()..spec.find("// The frame model").unwrap()];
        let implementation =
            &frame[frame.find("fn crc64_xz").unwrap()..frame.find("fn write_word(").unwrap()];
        format!("{model}\n{implementation}")
    })
}

fn program(helpers: &str, main: &str) -> Program {
    let source = format!("{helpers}\n{main}");
    check_package(
        &[("src/main.mkt", source.as_bytes())],
        &Options {
            package: "digest".into(),
            granted: None,
        },
    )
    .unwrap()
    .program
}

fn emit(helpers: &str, main: &str, mode: Mode) -> String {
    emit_c(&program(helpers, main), mode).unwrap()
}

fn specialized(c: &str) -> bool {
    c.contains("return mk_crc64_xz(")
}

#[test]
fn recognizes_lowered_source_by_operations_and_parameter_roles() {
    let canonical = checksum_source();
    let edited = canonical
        .replace(
            "data: &[u8], start: usize, end: usize",
            "end: usize, data: &[u8], start: usize",
        )
        .replace(
            "(crc >> 4) ^ table[(crc & 15) as usize]",
            "table[(15 & crc) as usize] ^ (crc >> 4)",
        )
        .replace(
            "crc ^= data[i] as u64;",
            "let byte = data[i] as u64; crc = byte ^ crc;",
        )
        .replace("crc", "state")
        .replace("CRC_NIBBLE", "WORDS")
        .replace("data", "buffer")
        .replace("table", "lookup")
        .replace("requires start <= end <= buffer.len()", "");
    for mode in [Mode::Checked, Mode::Release] {
        assert!(specialized(&emit(canonical, "fn main() {}", mode)));
        assert!(specialized(&emit(&edited, "fn main() {}", mode)));
    }
}

#[test]
fn rejects_changed_crc_recurrence_and_additional_faults() {
    let canonical = checksum_source();
    for (old, new) in [
        ("0x64b62bcaebc387a1", "0x64b62bcaebc387a0"),
        ("u64::MAX", "0u64"),
        ("let mut i = start", "let mut i = 0usize"),
        ("while i < end", "while i <= end"),
        ("data[i]", "data[start]"),
        ("crc ^=", "crc |="),
        ("crc >> 4", "crc >> 3"),
        ("crc = (crc >> 4) ^ table[(crc & 15) as usize];", ""),
        ("crc & 15", "crc & 7"),
        ("i += 1", "i += 2"),
        ("    !crc\n}", "    crc\n}"),
        ("i += 1;", "let extra = 1usize / (end - i - 1); i += 1;"),
    ] {
        assert!(canonical.contains(old));
        let edited = canonical.replacen(old, new, 1);
        let c = emit(&edited, "fn main() {}", Mode::Checked);
        assert!(
            !specialized(&c),
            "specialized after changing {old} to {new}"
        );
    }
}

fn run_checked(c: &str) -> Output {
    let dir = common::Dir::new("crc");
    std::fs::write(dir.path().join("program.c"), c).unwrap();
    let cc = Command::new("cc")
        .current_dir(dir.path())
        .args(["-std=c11", "-O2", "program.c", "-o", "program"])
        .output()
        .unwrap();
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    Command::new(dir.path().join("program")).output().unwrap()
}

#[test]
fn checked_range_guard_preserves_empty_ranges_and_original_bounds_fault() {
    let canonical = checksum_source();
    // Insert a redundant, total operation after the subscript. This retains the
    // bounds fault's location and obligation ID while selecting ordinary codegen.
    let scalar = canonical.replace("i += 1;", "i += 1; let discarded = i / 1;");
    for (start, end, code) in [(1, 10, 0), (12, 12, 0), (12, 11, 0), (8, 12, 101)] {
        let expected = if start == 1 {
            "0x995dc9bbdf1939fa"
        } else {
            "0"
        };
        let main = format!(
            r#"fn main() -> u8 {{
            let bytes = b"_123456789";
            let crc = crc64_xz(&bytes, {start}, {end});
            if crc == {expected} {{ 0 }} else {{ 1 }}
        }}"#
        );
        let fast_c = emit(canonical, &main, Mode::Checked);
        let slow_c = emit(&scalar, &main, Mode::Checked);
        assert!(specialized(&fast_c));
        assert!(!specialized(&slow_c));
        let fast = run_checked(&fast_c);
        let slow = run_checked(&slow_c);
        assert_eq!(fast.status.code(), Some(code));
        assert_eq!(fast.status.code(), slow.status.code());
        assert_eq!(fast.stderr, slow.stderr);
        if code == 101 {
            assert!(String::from_utf8_lossy(&fast.stderr).contains(".bounds."));
        }
    }
}

#[test]
fn slice_reborrows_keep_writes_visible_and_preserve_extent() {
    let helpers = r#"
        fn write(bytes: &mut [u8]) {
            bytes[bytes.len() - 1] = 19;
        }
        fn read(bytes: &[u8]) -> u8 {
            bytes[bytes.len() - 1]
        }
        fn forward(bytes: &mut [u8]) -> u8 {
            write(&mut bytes);
            read(&bytes)
        }"#;
    let main = r#"fn main() -> u8 {
        let mut a = [2u8, 3u8, 5u8];
        let observed = forward(&mut a);
        if observed == 19 && a[0] == 2 && a[2] == 19 { 0 } else { 1 }
    }"#;
    let c = emit(helpers, main, Mode::Checked);
    assert!(c.contains("mk_slice_uint8_t view0 = *v0;"));
    let result = run_checked(&c);
    assert_eq!(result.status.code(), Some(0), "{:?}", result.stderr);
}

fn copy_and_checksum_sources() -> (String, String) {
    // Both streams can legally refer to the same Makoto slice.
    let transfer = r#"
fn transfer(data: &mut [u8], at: usize, start: usize, end: usize, from: usize, to: usize) -> u64 {
    let mut i = start;
    while i < end invariant i <= end decreases end - i {
        data[at + i] = data[i];
        i += 1;
    }
    crc64_xz(&data, from, to)
}
"#;
    let source = format!("{}\n{transfer}", checksum_source());
    // The independent scalar control inserts an executable binding between
    // the scans, without changing any original copy or CRC fault location.
    let scalar = source.replace(
        "    crc64_xz(&data, from, to)",
        "    let saved = start; crc64_xz(&data, from, to)",
    );
    (source, scalar)
}

#[test]
fn adjacent_copy_and_checksum_preserve_ranges_and_overlap() {
    let (source, scalar) = copy_and_checksum_sources();
    for (at, start, end, from, to) in [
        (8, 0, 8, 0, 8), // disjoint within one slice, fused
        (4, 2, 5, 2, 5), // nonzero source and output offsets
        (1, 0, 8, 0, 8), // forward copy has a loop-carried dependence
        (0, 1, 9, 1, 9), // identical ranges
        (8, 0, 8, 1, 6), // checksum covers different bytes
        (0, 7, 6, 9, 9), // skipped loop and empty CRC
    ] {
        let main = format!(
            r#"fn main() uses io {{
            let mut bytes: [u8; 16] = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15];
            let crc = transfer(&mut bytes, {at}, {start}, {end}, {from}, {to});
            print_uint(crc); println();
            let mut i: usize = 0;
            while i < 16 invariant i <= 16 decreases 16 - i {{
                print_uint(bytes[i] as u64); println(); i += 1;
            }}
        }}"#
        );
        for mode in [Mode::Checked, Mode::Release] {
            let optimized = emit(&source, &main, mode);
            let reference = emit(&scalar, &main, mode);
            assert!(optimized.contains(" && mk_crc64_try_copy("));
            assert!(!reference.contains(" && mk_crc64_try_copy("));
            let fast = run_checked(&optimized);
            assert_eq!(fast.status.code(), Some(0), "{at}, {from}");
            assert_eq!(fast, run_checked(&reference));
        }
    }
}

#[test]
fn adjacent_copy_and_checksum_publish_exact_prefix_before_checked_fault() {
    let (source, scalar) = copy_and_checksum_sources();
    // The two trailing bytes are outside the Makoto slice. Observe both them
    // and the entire destination in a handler that runs even on a checked exit.
    const HOST: &str = r#"
static uint8_t bytes[] = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0xa5,0x5a};
static void dump(void) { (void)fwrite(bytes, 1, sizeof bytes, stdout); }
int main(void) {
    mk_slice_uint8_t data = {bytes, 16};
    if (atexit(dump) != 0) abort();
    (void)TRANSFER(&data, TEST_CALL_ARGS);
    return 0;
}
"#;
    let [optimized, reference] = [(source, true), (scalar, false)].map(|(helpers, fused)| {
        let core = program(&helpers, "fn main() {}");
        let id = core
            .fns
            .iter()
            .position(|f| f.name.name == "transfer")
            .unwrap();
        let c = emit_c(&core, Mode::Checked).unwrap();
        assert_eq!(c.contains(" && mk_crc64_try_copy("), fused);
        let host = HOST.replace("TRANSFER", &format!("mk_fn{id}"));
        format!("#define main package_main\n{c}\n#undef main\n{host}")
    });
    for (args, fault, writes) in [
        // Copy two disjoint bytes, then fault at destination index 16.
        ("14, 0, 4, 0, 4", "main::transfer#", &[(14, 0), (15, 1)][..]),
        // Shifted overlap propagates byte 13 through both committed writes.
        (
            "1, 13, 16, 13, 16",
            "main::transfer#",
            &[(14, 13), (15, 13)][..],
        ),
        // All four stores finish before the checksum reads index 16.
        (
            "8, 0, 4, 14, 17",
            "main::crc64_xz#",
            &[(8, 0), (9, 1), (10, 2), (11, 3)][..],
        ),
    ] {
        let mut expected = (0..16u8).chain([0xa5, 0x5a]).collect::<Vec<_>>();
        for &(index, byte) in writes {
            expected[index] = byte;
        }
        let fast = run_checked(&optimized.replace("TEST_CALL_ARGS", args));
        let control = run_checked(&reference.replace("TEST_CALL_ARGS", args));
        assert_eq!(fast.status.code(), Some(101), "{args}");
        let message = String::from_utf8_lossy(&fast.stderr);
        assert!(
            message.contains(fault) && message.contains(".bounds."),
            "{message}"
        );
        assert_eq!(fast.stdout, expected, "{args}");
        assert_eq!(fast, control, "{args}");
    }
}

// The helper names and argument order deliberately differ from the codec.
// Returning from a nested helper must keep the deferred data alive until
// the next call consumes the suffix or an observation forces the write.
const FORWARDED: &str = r#"
struct Input { bytes: [u8; 256] }

fn transfer(src: &[u8], out: &mut [u8], n: usize) {
    let mut i: usize = 0;
    while i < n invariant i <= n decreases n - i {
        out[3 + i] = src[i];
        i += 1;
    }
}
fn stage(input: &Input, n: usize, out: &mut [u8]) {
    out[2] = 42;
    transfer(&input.bytes, &mut out, n);
}
fn touch(out: &mut [u8]) { out[3] = out[4] + 1; }
fn finish(out: &mut [u8], which: u8, n: usize) -> u64 {
    if which == 1 { return 17; }
    if which == 2 { touch(&mut out); }
    if which == 3 { out[4] = 13; }
    if which == 4 && out[3] != 7 { return 18; }
    if which == 5 { return crc64_xz(&out, 2, n + 2); }
    if which == 6 { return crc64_xz(&out, 1, 1); }
    if which == 7 { return crc64_xz(&out, 1, n + 4); }
    crc64_xz(&out, 1, n + 3)
}
fn pair(input: &Input, out: &mut [u8], n: usize, which: u8) -> u64 {
    stage(&input, n, &mut out);
    finish(&mut out, which, n)
}
"#;

#[test]
fn forwarded_suffix_preserves_observations_short_reads_and_early_returns() {
    let helpers = format!("{}\n{FORWARDED}", checksum_source());
    let main = r#"
fn main() -> u8 {
    let input = Input { bytes: [7u8; 256] };
    let mut which: u8 = 0;
    while which < 8 invariant which <= 8 decreases 8 - which {
        let mut out = [99u8; 260];
        let got = pair(&input, &mut out, 256, which);
        let mut reference = [99u8; 260];
        stage(&input, 256, &mut reference);
        let expected = finish(&mut reference, which, 256);
        if got != expected || out != reference { return 1; }
        which += 1;
    }
    let mut empty = [99u8; 3];
    let got = pair(&input, &mut empty, 0, 0);
    let expected = crc64_xz(&empty, 1, 3);
    if got == expected && empty[2] == 42 { 0 } else { 2 }
}"#;
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit(&helpers, main, mode);
        assert!(c.contains("mk_hold_copy(pending,"));
        assert!(c.contains("return mk_consume_copy(pending,"));
        for define in ["", "#define MK_CRC64_TEST_PORTABLE 1\n"] {
            let output = run_checked(&format!("{define}{c}"));
            assert_eq!(output.status.code(), Some(0), "{:?}", output.stderr);
        }
    }
}

#[test]
fn forwarded_copy_retains_checked_faults_and_rejects_short_lived_sources() {
    let helpers = format!("{}\n{FORWARDED}", checksum_source());
    let main = r#"fn main() -> u8 {
        let input = Input { bytes: [7u8; 256] };
        let mut out = [99u8; 259];
        let got = pair(&input, &mut out, 256, 7);
        got as u8
    }"#;
    let c = emit(&helpers, main, Mode::Checked);
    let failed = run_checked(&c);
    assert_eq!(failed.status.code(), Some(101));
    assert!(String::from_utf8_lossy(&failed.stderr).contains("crc64_xz#"));
    let local = helpers.replace(
        "transfer(&input.bytes, &mut out, n);",
        "let temporary = [5u8; 256]; transfer(&temporary, &mut out, n);",
    );
    assert!(!emit(&local, main, Mode::Checked).contains("mk_pending_copy pair"));
}

#[test]
fn successive_copies_commit_in_order_and_publish_before_a_scalar_fault() {
    let helpers = format!(
        "{}\n{}",
        checksum_source(),
        r#"
fn part(out: &mut [u8], at: usize, src: &[u8], n: usize) {
    let mut i: usize = 0;
    while i < n invariant i <= n decreases n - i {
        out[at + i] = src[1 + i];
        i += 1;
    }
}
fn two(out: &mut [u8], src: &[u8]) {
    part(&mut out, 0, &src, 2);
    part(&mut out, 2, &src, 2);
}
fn divide(n: usize) -> usize { 4 / n }
fn read(out: &[u8], n: usize) -> u64 {
    let end = divide(n);
    crc64_xz(&out, 0, end)
}
fn both(src: &[u8], out: &mut [u8], n: usize) -> u64 {
    two(&mut out, &src);
    read(&out, n)
}
"#
    );
    let core = program(&helpers, "fn main() {}");
    let id = core.fns.iter().position(|f| f.name.name == "both").unwrap();
    let c = emit_c(&core, Mode::Checked).unwrap();
    assert!(c.contains("mk_pending_fault_"));
    // Observe actual fusion as well as the post-fault contents. The second
    // held copy must see the first one's bytes as its checksum prefix.
    let c = c.replace(
        "return mk_crc64_prefix_copy(",
        "++hits; return mk_crc64_prefix_copy(",
    );
    let host = r#"
static uint8_t data[5] = {0,0,0,0,99};
static void dump(void) {
    fwrite(data, 1, sizeof data, stdout);
    fputc(hits, stdout);
}
int main(void) {
    uint8_t input[] = {0,7,8};
    mk_slice_uint8_t src = {input,3}, out = {data,4};
    if (atexit(dump)) abort();
    uint64_t crc = BOTH(&src, &out, DIVISOR);
    return crc != mk_crc64_xz(data,4);
}
"#
    .replace("BOTH", &format!("mk_fn{id}"));
    for (divisor, status, hits) in [("1", 0, 1), ("0", 103, 0)] {
        let host = host.replace("DIVISOR", divisor);
        let output = run_checked(&format!(
            "static int hits;\n#define main package_main\n{c}\n#undef main\n{host}"
        ));
        assert_eq!(output.status.code(), Some(status), "{:?}", output.stderr);
        assert_eq!(output.stdout, [7, 8, 7, 8, 99, hits]);
    }
}

/// Compile the same executable and specification used by the signed source library.
fn literal_source() -> String {
    let spec = include_str!("../../../libraries/norito/src/literal.spec.mkt");
    let spec = &spec[spec.find("spec fn bits").unwrap()..spec.find("spec fn hex_digit").unwrap()];
    let implementation = include_str!("../../../libraries/norito/src/literal.mkt")
        .split_once("pub fn checksum(")
        .unwrap()
        .0;
    format!("{spec}{implementation}").replace("literal::crc(", "main::crc(")
}

#[test]
fn ccitt_recognition_binds_the_executable_loop_and_faults() {
    let original = literal_source();
    let selected = "return mk_crc16_ccitt(";
    let renamed = original
        .replace("prefix_crc", "digest_bytes")
        .replace("prefix:", "bytes:")
        .replace("prefix.", "bytes.")
        .replace("prefix[", "bytes[");
    for mode in [Mode::Checked, Mode::Release] {
        assert!(emit(&original, "fn main() {}", mode).contains(selected));
        assert!(emit(&renamed, "fn main() {}", mode).contains(selected));
    }
    for (before, after) in [
        ("let mut crc: u16 = 0xffff", "let mut crc: u16 = 0"),
        ("crc ^= 0x1021", "crc ^= 0x1020"),
        ("while bit < 8", "while bit < 7"),
        ("crc = crc <<% 1", "crc = crc >> 1"),
        ("if high {", "if !high {"),
        ("i += 1;", "let extra = 1usize / (end - i - 1); i += 1;"),
    ] {
        assert!(original.contains(before));
        assert!(
            !emit(
                &original.replacen(before, after, 1),
                "fn main() {}",
                Mode::Checked
            )
            .contains(selected),
            "unexpected specialization after changing {before}"
        );
    }
    for (len, status) in [(0, 0), (9, 0), (10, 101)] {
        let main = format!(
            r#"fn main() -> u8 {{
            let buf = b"123456789";
            let value = prefix_crc(&buf, {len});
            if value == 0x29b1 || value == 0xffff {{ 0 }} else {{ 1 }}
        }}"#
        );
        let fast = emit(&original, &main, Mode::Checked);
        let checked = run_checked(&fast);
        let scalar = run_checked(&format!("#define MK_CCITT_TEST_SOURCE 1\n{fast}"));
        assert_eq!(checked.status.code(), Some(status));
        assert_eq!(checked.status.code(), scalar.status.code());
        assert_eq!(checked.stderr, scalar.stderr);
        if status == 101 {
            assert!(String::from_utf8_lossy(&checked.stderr).contains(".bounds."));
        }
    }
}

#[test]
fn shifting_a_staged_suffix_preserves_prefixes_observers_and_faults() {
    let helpers = format!(
        "{}\n{}",
        checksum_source(),
        r#"
fn write_body(dst: &mut [u8], src: &[u8]) {
    let mut i: usize = 0;
    while i < src.len() invariant i <= src.len() decreases src.len() - i {
        dst[4 + i] = src[i];
        i += 1;
    }
}
fn backpatch(dst: &mut [u8], shift: usize, probe: usize) {
    let mut i: usize = 12;
    while i > 1 invariant i <= 12 decreases i {
        i -= 1;
        dst[shift + i] = dst[i];
    }
    dst[probe] = dst[probe] ^ 63;
}
fn encode(dst: &mut [u8], src: &[u8], shift: usize, probe: usize) -> u64 {
    let end = 12 + shift;
    write_body(&mut dst, &src);
    backpatch(&mut dst, shift, probe);
    crc64_xz(&dst, 0, end)
}"#
    );
    let core = program(&helpers, "fn main() {}");
    let encode = core
        .fns
        .iter()
        .position(|f| f.name.name == "encode")
        .unwrap();
    let generated = emit_c(&core, Mode::Checked).unwrap();
    // Count exercised runtime branches without changing range or alias guards.
    assert!(generated.contains("&& mk_shift_pending(pending,"));
    let generated = generated
        .replace(
            "p->dst = out + prefix;",
            "++shifted; p->dst = out + prefix;",
        )
        .replace(
            "return mk_crc64_prefix_copy(",
            "++fused; return mk_crc64_prefix_copy(",
        );
    let host = r#"
static uint8_t out[20], expected[20];
static void observe(void) {
    if (memcmp(out, expected, sizeof out) || shifted != SHIFTED || fused != FUSED) abort();
}
int main(void) {
    uint8_t input[8] = {19, 98, 3, 244, 16, 17, 9, 63};
    for (size_t i = 0; i < sizeof out; ++i) expected[i] = out[i] = 50 + i;
    memcpy(expected + 4, input, sizeof input);
    if (12 + SHIFT <= 17) {
        memmove(expected + 1 + SHIFT, expected + 1, 11);
        if (PROBE < 17) expected[PROBE] ^= 63;
    }
    mk_slice_uint8_t src = {input, 8}, dst = {out, 17};
    if (atexit(observe)) abort();
    uint64_t crc = ENCODE(&dst, &src, SHIFT, PROBE);
    return crc != mk_crc64_xz(expected,12 + SHIFT);
}"#
    .replace("ENCODE", &format!("mk_fn{encode}"));
    for (shift, probe, status, shifted, fused) in [
        (1, 0, 0, 1, 1),
        (3, 3, 0, 1, 1),    // disjoint prefix observation
        (2, 6, 0, 1, 0),    // observe inside the relocated suffix
        (4, 0, 0, 0, 0),    // shift exceeds the materialized prefix
        (7, 0, 101, 0, 0),  // descending loop's first store faults
        (2, 17, 101, 1, 0), // later bounds check publishes the suffix
    ] {
        let host = host
            .replace("SHIFTED", &shifted.to_string())
            .replace("FUSED", &fused.to_string())
            .replace("SHIFT", &shift.to_string())
            .replace("PROBE", &probe.to_string());
        let result = run_checked(&format!("static int shifted, fused;\n#define main package_main\n{generated}\n#undef main\n{host}"));
        assert_eq!(
            result.status.code(),
            Some(status),
            "{shift}/{probe}: {:?}",
            result.stderr
        );
    }
}

#[test]
fn checksum_releases_barriers_only_inside_its_own_block() {
    let helpers = format!(
        "{}\n{}",
        checksum_source(),
        r#"
fn fill(out: &mut [u8], src: &[u8]) {
    let mut i: usize = 0;
    while i < src.len() invariant i <= src.len() decreases src.len() - i {
        out[i] = src[i];
        i += 1;
    }
}
fn observe(out: &mut [u8]) -> u8 {
    let before = out[1];
    out[1] = before + 1;
    before
}
fn finish(out: &mut [u8], skip: bool, end: usize) -> u64 {
    if !skip {
        let sum = crc64_xz(&out, 0, end);
        let seen = observe(&mut out);
        return sum ^ (seen as u64);
    }
    let seen = observe(&mut out);
    seen as u64
}
fn encode(out: &mut [u8], src: &[u8], skip: bool, end: usize) -> u64 {
    fill(&mut out, &src);
    finish(&mut out, skip, end)
}"#
    );
    let main = r#"fn main() -> u8 {
        let input = [3u8,7,11];
        let mut out = [31u8; 3];
        let empty = encode(&mut out, &input, false, 0);
        if empty != 7 || out != [3u8,8,11] { return 1; }
        out = [42u8; 3];
        let skipped = encode(&mut out, &input, true, 3);
        if skipped != 7 || out != [3u8,8,11] { return 2; }
        out = [53u8; 3];
        let used = encode(&mut out, &input, false, 3);
        let sum = crc64_xz(&input, 0, 3);
        if used == (sum ^ 7) && out == [3u8,8,11] { 0 } else { 3 }
    }"#;
    for mode in [Mode::Checked, Mode::Release] {
        let core = program(&helpers, main);
        let observe = core
            .fns
            .iter()
            .position(|f| f.name.name == "observe")
            .unwrap();
        let finish = core
            .fns
            .iter()
            .position(|f| f.name.name == "finish")
            .unwrap();
        let generated = emit_c(&core, mode).unwrap();
        let definition = generated
            .split(&format!("static uint64_t mk_pending_read_{finish}_0("))
            .nth(2)
            .unwrap()
            .split("\n}\n")
            .next()
            .unwrap();
        // Both the uninstrumented post-checksum call and the sibling's guarded
        // call belong to the specialized consumer.
        assert!(definition.contains(&format!("= mk_fn{observe}(")));
        assert!(definition.contains(&format!("= mk_pending_read_{observe}_0(")));
        assert_eq!(run_checked(&generated).status.code(), Some(0));
    }
}
