//! Release-only recognition and differential execution of a single SHA-256 block.
mod common;

use makoto_cgen::{emit_library, Mode};
use makoto_front::{check_package, Options};
use std::{fs, process::Command};

const SOURCE: &str = include_str!("fixtures/sha256_block.mkt");
const GUARD: &str = "if (mk_sha256_available)";

fn emit(source: &str, mode: Mode) -> String {
    let main = format!("{source}\nfn main() {{}}");
    let options = Options { package: "hash".into(), granted: None };
    let p = check_package(&[("src/main.mkt", main.as_bytes())], &options).unwrap().program;
    emit_library(&p, mode, &["main".into()].into_iter().collect(), false).unwrap()
}

#[test]
fn release_recognition_binds_the_compression_and_its_helper() {
    let renamed = SOURCE.replace("rotate_right", "rot").replace("compress", "apply");
    assert!(emit(&renamed, Mode::Release).contains(GUARD));
    let annotated = SOURCE.replacen("while i < 16", "#[unroll] while i < 16", 1);
    let release = emit(&annotated, Mode::Release);
    assert!(release.contains(GUARD));
    assert!(release.lines().any(|line| line.trim() == "MK_UNROLL_LOOP"));
    assert!(!emit(SOURCE, Mode::Checked).contains("mk_sha256_block"));
    for (old, new) in [
        ("0x428a2f98", "0x428a2f99"),
        ("32 - bits", "31 - bits"),
        ("schedule[i - 7]", "schedule[i - 6]"),
        ("state[3] +% d", "state[3] +% e"),
    ] {
        assert!(SOURCE.contains(old));
        assert!(!emit(&SOURCE.replace(old, new), Mode::Release).contains("mk_sha256_block"));
    }
}

#[test]
fn release_matches_scalar_on_arbitrary_chaining_states() {
    let dir = common::Dir::new("sha256-block");
    let unit = dir.path().join("block.c");
    let exe = dir.path().join("block");
    let c = emit(SOURCE, Mode::Release);
    assert!(c.contains(GUARD));
    fs::write(&unit, c + r#"
static uint32_t next_word(uint32_t *rng) {
    *rng = *rng * UINT32_C(1664525) + UINT32_C(1013904223);
    return *rng;
}
int main(void) {
#if !defined(MK_SHA256_TEST_PORTABLE) && defined(__APPLE__) && defined(__aarch64__) && defined(__ARM_FEATURE_SHA2)
    _Static_assert(mk_sha256_available, "the Apple SHA2 target must select the kernel");
#endif
    uint32_t rng = 0;
    for (unsigned sample = 0; sample < 256; ++sample) {
        mk_a8_uint32_t state;
        mk_a64_uint8_t block;
        for (unsigned i = 0; i < 8; ++i) state.data[i] = next_word(&rng);
        for (unsigned i = 0; i < 64; ++i) block.data[i] = (uint8_t)(next_word(&rng) >> 24);
        makoto_4hash_4main_compress(&state, &block);
        if (fwrite(state.data, sizeof(state.data), 1, stdout) != 1) return 1;
    }
    return 0;
}
"#).unwrap();
    let run = |flags: &[&str]| {
        let cc = Command::new("cc").args(["-std=c11", "-O3", "-Wall", "-Werror"]).args(flags)
            .arg(&unit).arg("-o").arg(&exe).output().unwrap();
        assert!(cc.status.success(), "{}", String::from_utf8_lossy(&cc.stderr));
        let output = Command::new(&exe).output().unwrap();
        assert!(output.status.success());
        assert_eq!(output.stdout.len(), 256 * 32);
        output.stdout
    };
    assert_eq!(run(&[]), run(&["-DMK_SHA256_TEST_PORTABLE=1"]));
}

const WORD_PAIR: &str = include_str!("fixtures/sha256_word_pair.mkt");
const PAIR_GUARD: &str = "if (!(mk_sha256_available && mk_sha256_pair_words(";

#[test]
fn paired_word_compression_requires_two_independent_exact_calls() {
    let source = format!("{SOURCE}\n{WORD_PAIR}");
    let renamed = source.replace("compress", "update").replace("together", "two");
    assert!(emit(&renamed, Mode::Release).contains(PAIR_GUARD));
    let shared = source.replace("compress_words(&mut b, &x);", "compress_words(&mut b, &w); b[0] = 17;");
    assert!(emit(&shared, Mode::Release).contains(PAIR_GUARD));
    assert!(!emit(&source, Mode::Checked).contains(PAIR_GUARD));
    for (old, new) in [
        ("compress_words(&mut b, &x);", "compress_words(&mut a, &x);"),
        ("compress_words(&mut b, &x);", "b[0] = 0; compress_words(&mut b, &x);"),
        ("block[at + 1] = (word >> 16)", "block[at + 1] = (word >> 8)"),
        ("0x428a2f98", "0x428a2f99"),
    ] {
        assert!(source.contains(old));
        assert!(!emit(&source.replace(old, new), Mode::Release).contains(PAIR_GUARD));
    }
}

#[test]
fn only_potential_external_aliases_need_a_runtime_overlap_check() {
    let source = format!("{SOURCE}\n{WORD_PAIR}\n{}", r#"
pub fn local_pair(block: &[u32; 16], seed: [u32; 8]) -> u32 {
    let mut left = seed;
    let mut right = seed;
    compress_words(&mut left, &block);
    compress_words(&mut right, &block);
    left[0] ^ right[7]
}
"#);
    let c = emit(&source, Mode::Release);
    let mut flags: Vec<_> = c.lines().filter(|l| l.contains(PAIR_GUARD))
        .map(|line| line.trim_end().ends_with(", 1))) {")).collect();
    flags.sort();
    assert_eq!(flags, [false, true]);
    assert!(c.lines().any(|l| l.contains(PAIR_GUARD) && l.trim_end().ends_with(", 0))) {")));
}

#[test]
fn paired_word_compression_matches_two_byte_blocks_and_preserves_alias_order() {
    let source = format!("{SOURCE}\n{WORD_PAIR}");
    let c = emit(&source, Mode::Release);
    assert!(c.contains(PAIR_GUARD));
    let dir = common::Dir::new("sha256-pair");
    let unit = dir.path().join("pair.c");
    let exe = dir.path().join("pair");
    fs::write(&unit, c + r#"
static uint32_t next(uint32_t *rng) {
    *rng = *rng * UINT32_C(1664525) + UINT32_C(1013904223);
    return *rng;
}
static void byte_reference(mk_a8_uint32_t *state, const mk_a16_uint32_t *words) {
    mk_a64_uint8_t bytes;
    for (unsigned i = 0; i < 16; ++i) {
        uint32_t w = words->data[i];
        for (unsigned j = 0; j < 4; ++j) bytes.data[4*i+j] = (uint8_t)(w >> (24-8*j));
    }
    makoto_4hash_4main_compress(state, &bytes);
}
int main(void) {
    uint32_t rng = 123;
    for (unsigned sample = 0; sample < 256; ++sample) {
        mk_a8_uint32_t a, b;
        mk_a16_uint32_t x, y;
        for (unsigned i = 0; i < 8; ++i) { a.data[i] = next(&rng); b.data[i] = next(&rng); }
        for (unsigned i = 0; i < 16; ++i) { x.data[i] = next(&rng); y.data[i] = next(&rng); }
        mk_a8_uint32_t expected_a = a, expected_b = b;
        const mk_a16_uint32_t *second = sample % 2 ? &x : &y;
        byte_reference(&expected_a, &x);
        byte_reference(&expected_b, second);
        makoto_4hash_4main_together(&a, &x, &b, second);
        if (memcmp(&a, &expected_a, sizeof a) || memcmp(&b, &expected_b, sizeof b)) return 1;
        byte_reference(&expected_a, &x);
        byte_reference(&expected_a, &y);
        makoto_4hash_4main_together(&a, &x, &a, &y);
        if (memcmp(&a, &expected_a, sizeof a)) return 2;
    }
#if defined(__aarch64__) && defined(__ARM_FEATURE_SHA2) && !defined(MK_SHA256_TEST_PORTABLE)
    uint32_t area[32] = {0}, source[16] = {0}, state[8] = {0};
    if (mk_sha256_pair_words(area+5, source, state, area, 1)) return 3;
#endif
    return 0;
}
"#).unwrap();
    for flags in [&[][..], &["-DMK_SHA256_TEST_PORTABLE=1"][..]] {
        let cc = Command::new("cc").args(["-std=c11", "-O3", "-Wall", "-Werror"]).args(flags)
            .arg(&unit).arg("-o").arg(&exe).output().unwrap();
        assert!(cc.status.success(), "{}", String::from_utf8_lossy(&cc.stderr));
        assert!(Command::new(&exe).status().unwrap().success());
    }
}

const PREFIX: &str = include_str!("fixtures/sha256_prefix.mkt");
const PREFIX_GUARD: &str = "if (mk_sha256_available && mk_sha256_try_prefix(";

// Both standalone calls have the same availability guard. Check each
// call site so a missing specialization cannot hide behind another.
const RELEASE_PATHS: [&str; 4] = [
    "mk_sha256_block(v0->data, v1->data);",
    "mk_sha256_compress_words(v0->data, v1->data);",
    PAIR_GUARD,
    PREFIX_GUARD,
];

fn alternative_round(source: &str) -> String {
    source
        .replace("(word >> bits) | (word <<% (32 - bits))",
                 "(word <<% (32 -% bits)) ^ (word >> bits)")
        .replace("rotate_right(x, 7) ^ rotate_right(x, 18)",
                 "rotate_right(x, 18) ^ rotate_right(x, 7)")
        .replace("rotate_right(e, 6) ^ rotate_right(e, 11) ^ rotate_right(e, 25)",
                 "rotate_right(e, 25) ^ (rotate_right(e, 6) ^ rotate_right(e, 11))")
        .replace("rotate_right(a, 2) ^ rotate_right(a, 13) ^ rotate_right(a, 22)",
                 "rotate_right(a, 13) ^ rotate_right(a, 22) ^ rotate_right(a, 2)")
        .replace("(e & f) ^ ((!e) & g)", "g ^ (e & (f ^ g))")
        .replace("(a & b) ^ (a & c) ^ (b & c)", "a ^ ((a ^ b) & (a ^ c))")
        .replace("h +% sum1 +% choose", "choose +% (sum1 +% h)")
        .replace("sum0 +% majority", "majority +% sum0")
        .replace("d +% t1", "t1 +% d")
        .replace("t1 +% t2", "t2 +% t1")
}

#[test]
fn equivalent_rounds_share_all_release_paths_only() {
    let source = format!("{SOURCE}\n{WORD_PAIR}\n{PREFIX}");
    let second = source
        .replace("(e & f) ^ ((!e) & g)", "(g & !e) | (f & e)")
        .replace("(a & b) ^ (a & c) ^ (b & c)", "(b & c) | ((b | c) & a)")
        .replace("(word >> bits) |", "(word >> bits) +%")
        .replace("h +% sum1 +% choose", "sum1 +% choose +% h");
    for variant in [alternative_round(&source), second] {
        let release = emit(&variant, Mode::Release);
        let checked = emit(&variant, Mode::Checked);
        for guard in RELEASE_PATHS {
            assert!(release.contains(guard), "{guard}");
            assert!(!checked.contains(guard));
        }
    }
}

#[test]
fn equivalent_shapes_still_bind_operands_constants_and_uses() {
    let source = alternative_round(&format!("{SOURCE}\n{WORD_PAIR}\n{PREFIX}"));
    for (old, new) in [
        ("g ^ (e & (f ^ g))", "f ^ (e & (f ^ g))"),
        ("a ^ ((a ^ b) & (a ^ c))", "a ^ ((a ^ b) | (a ^ c))"),
        ("32 -% bits", "31 -% bits"),
        ("word <<%", "word <<"),
        ("0x428a2f98", "0x428a2f99"),
        ("sum1 +% h", "sum1 +% g"),
        ("sum1 +% h", "sum1 + h"),
        ("schedule[i - 7]", "schedule[i - 6]"),
        ("rotate_right(a, 22)", "rotate_right(a, 21)"),
        ("rotate_right(e, 11)", "rotate_right(f, 11)"),
        ("rotate_right(e, 6) ^", "rotate_right(e, 6) |"),
        ("let choose = g ^ (e & (f ^ g));",
         "let fg = f ^ g; let choose = g ^ (e & fg); g = fg;"),
    ] {
        assert!(source.contains(old), "{old}");
        let release = emit(&source.replace(old, new), Mode::Release);
        for guard in RELEASE_PATHS {
            assert!(!release.contains(guard), "{old} -> {new} unexpectedly enabled {guard}");
        }
    }
}

#[test]
fn prefix_optimization_binds_the_round_function_and_schedule() {
    let source = format!("{SOURCE}\n{PREFIX}");
    let renamed = source.replace("compress_prefix", "advance").replace("rotate_right", "rot");
    assert!(emit(&renamed, Mode::Release).contains(PREFIX_GUARD));
    assert!(!emit(&source, Mode::Checked).contains("mk_sha256_try_prefix"));
    for (before, after) in [
        ("0x428a2f98", "0x428a2f99"),
        ("32 - bits", "31 - bits"),
        ("schedule[i - 7]", "schedule[i - 6]"),
        ("[a, b, c, d, e, f, g, h]", "[a, b, c, d, e, f, h, g]"),
        ("while i < count", "while i < 16"),
    ] {
        assert!(source.contains(before));
        assert!(!emit(&source.replace(before, after), Mode::Release).contains(PREFIX_GUARD));
    }
}

#[test]
fn every_prefix_matches_the_portable_state_schedule_and_untouched_tail() {
    let dir = common::Dir::new("sha256-prefix");
    let unit = dir.path().join("prefix.c");
    let exe = dir.path().join("prefix");
    let source = format!("{SOURCE}\n{WORD_PAIR}\n{PREFIX}");
    let c = emit(&source, Mode::Release);
    assert!(c.contains(PREFIX_GUARD));
    assert!(c.contains("mk_sha256_compress_words(v0->data, v1->data);"));
    let harness = r#"
static uint32_t random_word(uint32_t *seed) {
    *seed = *seed * UINT32_C(1664525) + UINT32_C(1013904223);
    return *seed;
}
int main(void) {
    uint32_t seed = 8962;
    for (unsigned n = 16; n <= 64; ++n) {
        for (unsigned trial = 0; trial < 16; ++trial) {
            mk_a8_uint32_t initial;
            mk_a64_uint32_t input;
            for (unsigned i = 0; i < 8; ++i) initial.data[i] = random_word(&seed);
            for (unsigned i = 0; i < 64; ++i) input.data[i] = random_word(&seed);
            mk_a64_uint32_t schedule = input;
            mk_a8_uint32_t v = makoto_4hash_4main_compress_prefix(&initial, &schedule, n);
            for (unsigned i = 0; i < 64; ++i) {
                if ((i < 16 || i >= n) && schedule.data[i] != input.data[i]) return 1;
            }
            if (n == 64) {
                mk_a16_uint32_t words;
                memcpy(words.data, input.data, sizeof words);
                mk_a8_uint32_t digest = initial;
                makoto_4hash_4main_compress_words(&digest, &words);
                for (unsigned i = 0; i < 8; ++i)
                    if (initial.data[i] + v.data[i] != digest.data[i]) return 2;
            }
            if (mk_sha256_available) {
                uint32_t scratch[8];
                (void)scratch; // The portable macro ignores its arguments.
                mk_a64_uint32_t before = input;
                if (mk_sha256_try_prefix(input.data + 16, input.data, n, scratch)) return 3;
                if (memcmp(&input, &before, sizeof input)) return 4;
                if (mk_sha256_try_prefix(initial.data, input.data, n, scratch) != (n % 4 == 0)) return 5;
                if (n % 4 && memcmp(&input, &before, sizeof input)) return 6;
            }
            if (!fwrite(&v, sizeof v, 1, stdout) || !fwrite(&schedule, sizeof schedule, 1, stdout)) return 7;
        }
    }
    return 0;
}
"#;
    fs::write(&unit, c + harness).unwrap();
    let run = |flags: &[&str]| {
        let cc = Command::new("cc").args(["-std=c11", "-O3", "-Wall", "-Werror"]).args(flags)
            .arg(&unit).arg("-o").arg(&exe).output().unwrap();
        assert!(cc.status.success(), "{}", String::from_utf8_lossy(&cc.stderr));
        let output = Command::new(&exe).output().unwrap();
        assert!(output.status.success(), "prefix comparison failed: {}", output.status);
        assert_eq!(output.stdout.len(), 49 * 16 * 72 * 4);
        output.stdout
    };
    let portable = ["-DMK_SHA256_TEST_PORTABLE=1"];
    let reference = run(&portable);
    assert!(run(&[]) == reference);
    let alternative = emit(&alternative_round(&source), Mode::Release);
    assert!(alternative.contains(PREFIX_GUARD));
    fs::write(&unit, alternative + harness).unwrap();
    assert!(run(&portable) == reference);
    assert!(run(&[]) == reference);
}

const BYTE_PAIR: &str = r#"
pub fn joined(a: &mut [u32; 8], x: &[u8; 64], b: &mut [u32; 8], y: &[u8; 64]) {
    compress(&mut a, &x);
    compress(&mut b, &y);
}
"#;
const BYTE_PAIR_GUARD: &str = "if (!(mk_sha256_available && mk_sha256_pair_bytes(";

#[test]
fn byte_pair_requires_exact_independent_compressions() {
    let source = format!("{SOURCE}\n{BYTE_PAIR}");
    let release = emit(&source.replace("compress", "update"), Mode::Release);
    assert!(release.contains(BYTE_PAIR_GUARD));
    assert!(!emit(&source, Mode::Checked).contains("mk_sha256_pair_bytes"));
    assert!(!emit(SOURCE, Mode::Release).contains("mk_sha256_pair_bytes"));
    let shared = source.replace("compress(&mut b, &y);", "compress(&mut b, &x);");
    assert!(emit(&shared, Mode::Release).contains(BYTE_PAIR_GUARD));
    for (old, new) in [
        ("compress(&mut b, &y);", "compress(&mut a, &y);"),
        ("compress(&mut b, &y);", "b[1] = 2; compress(&mut b, &y);"),
        ("0x428a2f98", "0x428a2f99"),
        ("32 - bits", "31 - bits"),
    ] {
        assert!(source.contains(old));
        assert!(!emit(&source.replace(old, new), Mode::Release).contains(BYTE_PAIR_GUARD));
    }
    let mixed = BYTE_PAIR.replace("y: &[u8; 64]", "y: &[u32; 16]")
        .replace("compress(&mut b, &y);", "compress_words(&mut b, &y);");
    let words = WORD_PAIR.split_once("pub fn together").unwrap().0;
    let c = emit(&format!("{SOURCE}\n{words}\n{mixed}"), Mode::Release);
    assert!(!c.contains(PAIR_GUARD) && !c.contains(BYTE_PAIR_GUARD));
}

#[test]
fn paired_bytes_match_unpaired_calls_and_preserve_alias_order() {
    let c = emit(&format!("{SOURCE}\n{BYTE_PAIR}"), Mode::Release);
    assert!(c.contains(BYTE_PAIR_GUARD));
    let dir = common::Dir::new("sha256-byte-pair");
    let unit = dir.path().join("bytes.c");
    let exe = dir.path().join("bytes");
    fs::write(&unit, c + r#"
int main(void) {
    for (unsigned i = 0; i < 256; ++i) {
        mk_a8_uint32_t a = {{i}}, b = {{i+1}};
        mk_a64_uint8_t x, y;
        for (unsigned j = 0; j < 64; ++j) {
            x.data[j] = (uint8_t)(i + 3*j);
            y.data[j] = (uint8_t)(7*i - j);
        }
        const mk_a64_uint8_t *next = i & 1 ? &x : &y;
        mk_a8_uint32_t left = a, right = b;
        makoto_4hash_4main_compress(&left, &x);
        makoto_4hash_4main_compress(&right, next);
        makoto_4hash_4main_joined(&a, &x, &b, next);
        if (memcmp(&a, &left, sizeof a) || memcmp(&b, &right, sizeof b)) return 1;
        makoto_4hash_4main_compress(&left, &x);
        makoto_4hash_4main_compress(&left, &y);
        makoto_4hash_4main_joined(&a, &x, &a, &y);
        if (memcmp(&a, &left, sizeof a)) return 2;
    }
#ifndef mk_sha256_pair_bytes
    uint32_t states[24] = {0};
    uint8_t msg[65] = {0};
    if (mk_sha256_pair_bytes(states, msg, states+7, msg, 1)) return 3;
    if (mk_sha256_pair_bytes(states, msg, states+8, (uint8_t *)states+31, 1)) return 4;
    if (!mk_sha256_pair_bytes(states, msg+1, states+8, msg, 1)) return 5;
#endif
    return 0;
}
"#).unwrap();
    for flags in [&[][..], &["-DMK_SHA256_TEST_PORTABLE=1"][..]] {
        let cc = Command::new("cc").args(["-std=c11", "-O3", "-Wall", "-Werror"]).args(flags)
            .arg(&unit).arg("-o").arg(&exe).output().unwrap();
        assert!(cc.status.success(), "{}", String::from_utf8_lossy(&cc.stderr));
        assert!(Command::new(&exe).status().unwrap().success());
    }
}
