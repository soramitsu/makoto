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
