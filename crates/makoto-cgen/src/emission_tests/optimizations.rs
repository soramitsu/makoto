use super::{function, implementation, program};
use crate::{Mode, emit_c};

#[test]
fn static_lookup_tables_require_element_reads_and_distinguish_signed_carriers() {
    let p = program(
        r#"
        fn first(at: usize) -> u32 { let table: [u32; 8] = [1,2,3,4,5,6,7,8]; table[at] }
        fn second(at: usize) -> u32 { let table: [u32; 8] = [1,2,3,4,5,6,7,8]; table[at] }
        fn signed(at: usize) -> i32 { let table: [i32; 8] = [1,2,3,4,5,6,7,8]; table[at] }
        fn sample(at: usize) -> [u32; 8] {
            let table: [u32; 8] = [1,2,3,4,5,6,7,8];
            let value = table[at];
            table
        }
        fn extent() -> usize { let table: [u32; 8] = [1,2,3,4,5,6,7,8]; table.len() }
        fn main() {}
    "#,
    );
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit_c(&p, mode).unwrap();
        assert_eq!(c.matches("static const mk_a8_uint32_t mk_table").count(), 2);
        assert!(implementation(&c, &p, "first").contains("mk_table0"));
        assert!(implementation(&c, &p, "second").contains("mk_table0"));
        assert!(implementation(&c, &p, "signed").contains("mk_table1"));
        for name in ["sample", "extent"] {
            assert!(!implementation(&c, &p, name).contains("mk_table"));
        }
    }
}

#[test]
fn unroll_inference_accounts_for_every_call_and_leaves_public_ranges_open() {
    const FOLD: &str = r#"
        fn reduce(start: usize, end: usize, seed: u8) -> u8 {
            let mut s = seed;
            let mut i = start;
            while i < end decreases end - i {
                s = (s *% 11) +% (i as% u8);
                i += 1;
            }
            s
        }
        fn local(seed: u8) -> u8 {
            let mut s = seed;
            let mut i = 0usize;
            while i < 5 decreases 5 - i {
                s = (s *% 11) +% (i as% u8);
                i += 1;
            }
            s
        }
        fn main() -> u8 {
            let lo = 8usize;
            let hi = 13usize;
            let alias = hi;
            reduce(lo, alias, local(7))
        }
    "#;
    let p = program(FOLD);
    let checked = emit_c(&p, Mode::Checked).unwrap();
    let release = emit_c(&p, Mode::Release).unwrap();
    let always = crate::emit::INLINE_ALWAYS;
    let hinted = |c: &str, p: &_, name| {
        implementation(c, p, name)
            .lines()
            .any(|line| line.trim() == "MK_UNROLL_LOOP")
    };
    assert!(!checked.contains("MK_UNROLL_LOOP"));
    assert!(hinted(&release, &p, "reduce"));
    assert!(hinted(&release, &p, "local"));
    assert!(release.contains(&format!(
        "{always}uint8_t mk_fn{}(",
        function(&p, "reduce").0
    )));
    assert!(!release.contains(&format!(
        "{always}uint8_t mk_fn{}(",
        function(&p, "local").0
    )));

    for source in [
        format!("{FOLD}\nfn externally_bounded(end: usize) -> u8 {{ reduce(8, end, 3) }}"),
        FOLD.replace("let hi = 13usize", "let hi = 260usize"),
        FOLD.replace("fn reduce(", "pub fn reduce("),
        FOLD.replace("let hi = 13usize", "let hi = 8usize"),
    ] {
        let p = program(&source);
        let c = emit_c(&p, Mode::Release).unwrap();
        assert!(!hinted(&c, &p, "reduce"));
        assert!(hinted(&c, &p, "local"));
    }
}

#[test]
fn expensive_results_keep_the_ordinary_entry_for_nonconstant_or_multiple_lane_reads() {
    const SOURCE: &str = r#"
        fn scramble(x: u32) -> u32 {
            let folded = (x *% 739) ^ (x >> 7);
            let mixed = (folded +% 167) *% (folded ^ 303);
            (mixed >> 3) ^ ((mixed +% x) *% 109)
        }
        fn pair(x: u32) -> [u32; 2] { [scramble(x), scramble(x +% 17)] }
        fn known(x: u32) -> u32 { let pair = pair(x); let alias = pair; alias[1] }
        fn runtime(x: u32, at: usize) -> u32 { let pair = pair(x); pair[at] }
        fn two(x: u32) -> u32 { let pair = pair(x); pair[0] ^ pair[1] }
        fn main() {}
    "#;
    let p = program(SOURCE);
    let id = function(&p, "pair").0;
    let c = emit_c(&p, Mode::Release).unwrap();
    assert!(implementation(&c, &p, "known").contains(&format!("mk_project_fn{id}(")));
    for name in ["runtime", "two"] {
        let body = implementation(&c, &p, name);
        assert!(body.contains(&format!("mk_fn{id}(")));
        assert!(!body.contains("mk_project_fn"));
    }
    assert!(!emit_c(&p, Mode::Checked).unwrap().contains("mk_project_fn"));
    let shared = SOURCE.replace(
        "[scramble(x), scramble(x +% 17)]",
        "let value = scramble(x); [value, value]",
    );
    let p = program(&shared);
    assert!(!emit_c(&p, Mode::Release).unwrap().contains("mk_project_fn"));
}

#[test]
fn sha_pair_alias_checks_depend_on_owned_or_borrowed_state() {
    let compressor = include_str!("../../../kamotsu/tests/fixtures/sha256_block.mkt");
    let words = include_str!("../../../kamotsu/tests/fixtures/sha256_word_pair.mkt");
    let source = format!(
        r#"
        {compressor}
        {words}
        fn with_owned(w: &[u32;16], x: &[u32;16]) -> u32 {{
            let mut a = [0u32;8];
            let mut b = [1u32;8];
            compress_words(&mut a, &w);
            compress_words(&mut b, &x);
            a[0] ^ b[0]
        }}
        fn main() {{}}
    "#
    );
    let p = program(&source);
    let checked = emit_c(&p, Mode::Checked).unwrap();
    assert!(!checked.contains("mk_sha256_pair_words"));
    let release = emit_c(&p, Mode::Release).unwrap();
    let guard = |name| {
        implementation(&release, &p, name)
            .lines()
            .find(|line| line.contains("if (!(mk_sha256_available && mk_sha256_pair_words("))
            .unwrap()
    };
    assert!(guard("together").ends_with(", 1))) {"));
    assert!(guard("with_owned").ends_with(", 0))) {"));
}

#[test]
fn utf8_substitution_binds_the_scalar_decoder_and_contains_invalid_ranges() {
    let source = include_str!("../../../../examples/scalar-text/src/main.mkt");
    let fixture = program(source);
    let accepts = function(&fixture, "accepts");
    assert!(crate::utf8_words::recognize(&fixture, accepts));
    let renamed = source
        .replace("accepts(", "recognizes_utf8(")
        .replace("lead", "head_byte");
    let moved = program(&renamed);
    assert!(crate::utf8_words::recognize(
        &moved,
        function(&moved, "recognizes_utf8")
    ));

    let changed = source.replace("second >= 0x90", "second > 0x90");
    assert_ne!(source, changed);
    let changed = program(&changed);
    assert!(!crate::utf8_words::recognize(
        &changed,
        function(&changed, "accepts")
    ));
    for mode in [Mode::Checked, Mode::Release] {
        let original = emit_c(&fixture, mode).unwrap();
        let body = implementation(&original, &fixture, "accepts");
        let guard = body
            .lines()
            .find(|line| line.contains("mk_utf8_vector_available"))
            .unwrap();
        assert!(guard.contains("v1 <= v2 && v2 <= v0->len"));
        assert!(body.contains("v1 == v2 || mk_utf8_valid(v0->data + v1, v2 - v1)"));
        assert!(!emit_c(&changed, mode).unwrap().contains("mk_utf8_valid("));
    }
}
