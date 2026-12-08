use super::{implementation, program};
use crate::{Mode, emit_c};

const STREAMS: &str = r#"
fn transform(data: &mut [i32], left: usize, right: usize, dst: usize, low: usize, high: usize, shift: u32, scale: i32) -> usize {
    let mut i = low;
    while i < high decreases high - i {
        data[dst + i] = (data[left + i] >> shift) -% (data[right + i] *% scale);
        i += 1;
    }
    i
}
fn main() {}
"#;

#[test]
fn a_signed_two_stream_map_checks_each_extent_shift_and_overlap_before_entering() {
    let p = program(STREAMS);
    let checked = emit_c(&p, Mode::Checked).unwrap();
    let transformed = implementation(&checked, &p, "transform");
    let bulk = transformed
        .lines()
        .find(|line| line.contains("&& mk_bulk_map32_"))
        .unwrap();
    for offset in ["v1", "v2", "v3"] {
        assert!(
            bulk.contains(&format!(
                "{offset} <= (*v0).len && v5 <= (*v0).len - {offset}"
            )),
            "{bulk}"
        );
    }
    assert!(bulk.contains("v6 < 32U"), "{bulk}");
    assert!(bulk.contains("(const uint32_t *[]){"), "{bulk}");
    assert!(bulk.contains("(const uint64_t[]){"), "{bulk}");
    assert!(transformed[transformed.find(bulk).unwrap()..].contains("for (;;)"));
    for input in ["s0", "s1"] {
        assert!(checked.contains(&format!("if (d != {input} &&")), "{input}");
    }
    assert!(
        checked
            .lines()
            .any(|line| line.contains("mk_i_shr(x") && line.contains(", 32, 1)"))
    );

    let shifting_each_element = STREAMS.replace(">> shift", ">> (data[right + i] as% u32)");
    let p = program(&shifting_each_element);
    assert!(
        !emit_c(&p, Mode::Checked)
            .unwrap()
            .contains("&& mk_bulk_map32_")
    );
}

#[test]
fn copy_overlap_guards_follow_the_walk_direction_and_word_fill_checks_byte_repetition() {
    let p = program(
        r#"
        fn move_words(data: &mut [u32], from: usize, to: usize, low: usize, high: usize) {
            let mut i = high;
            while i > low decreases i - low {
                i -= 1;
                data[to + i] = data[from + i];
            }
            let mut i = low;
            while i < high decreases high - i {
                data[from + i] = data[to + i];
                i += 1;
            }
        }
        fn fill_words(data: &mut [u32], start: usize, end: usize, value: u32) {
            let mut i = start;
            while i < end decreases end - i {
                data[i] = value;
                i += 1;
            }
        }
        fn fill_bytes(data: &mut [u8], start: usize, end: usize, value: u8) {
            let mut i = start;
            while i < end decreases end - i {
                data[i] = value;
                i += 1;
            }
        }
        fn main() {}
    "#,
    );
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit_c(&p, mode).unwrap();
        let movements = implementation(&c, &p, "move_words");
        assert!(
            movements.contains("&& mk_bulk_copy32(")
                && movements.contains("&& mk_bulk_backcopy32(")
        );
        let kernel = |name: &str| {
            c.split_once(&format!("{name}(uint32_t *out"))
                .unwrap()
                .1
                .split_once("\n}")
                .unwrap()
                .0
        };
        assert!(kernel("mk_bulk_copy32").contains("if (d > s) return 0;"));
        assert!(kernel("mk_bulk_backcopy32").contains("if (d < s) return 0;"));
        for name in ["mk_bulk_copy32", "mk_bulk_backcopy32"] {
            let code = kernel(name);
            assert!(code.contains("if (d == s) return 1;"));
            assert!(code.contains("__builtin_memmove(out, in, count * sizeof(uint32_t));"));
        }
        assert!(implementation(&c, &p, "fill_words").contains("&& mk_bulk_fill32("));
        assert!(implementation(&c, &p, "fill_bytes").contains("&& mk_bulk_fill8("));
        assert!(c.contains(
            "count >= 512 / sizeof(*dst) && value == (UINT32_MAX / UINT8_MAX) * (uint8_t)value"
        ));
        assert!(c.contains("for (size_t i = 0; i < count; i++) dst[i] = value;"));
        assert!(c.contains("__builtin_memset((uint8_t *)out + first, (uint8_t)args[0], count);"));
    }
}

#[test]
fn checked_shift_and_arithmetic_sites_control_eligibility_of_a_bulk_map() {
    const SOURCE: &str = r#"
        fn map(out: &mut [WORD], input: &[WORD], end: usize, scalar: WORD) {
            let mut i = 0usize;
            while i < end decreases end - i {
                out[i] = EXPR;
                i += 1;
            }
        }
        fn main() {}
    "#;
    for (word, ordinary, wrapping) in [
        ("u8", "input[i] + scalar", "input[i] +% scalar"),
        ("i16", "input[i] - scalar", "input[i] -% scalar"),
        ("u32", "input[i] * scalar", "input[i] *% scalar"),
        ("i64", "input[i] << 3", "input[i] <<% 3"),
    ] {
        let make_program = |expr| program(&SOURCE.replace("WORD", word).replace("EXPR", expr));
        let checked = |p| emit_c(p, Mode::Checked).unwrap();
        let ordinary = make_program(ordinary);
        let wrapping = make_program(wrapping);
        let exact = checked(&ordinary);
        assert!(!exact.contains("&& mk_bulk_map"), "{word}");
        assert!(checked(&wrapping).contains("&& mk_bulk_map"), "{word}");
        let release = emit_c(&ordinary, Mode::Release).unwrap();
        assert!(release.contains("&& mk_bulk_map"), "{word}");
        assert!(
            exact
                .lines()
                .any(|line| line.contains("mk_checked_fault(") && line.ends_with(", 102);"))
        );
        assert!(!release.contains("mk_checked_fault("));
    }
}

#[test]
fn expensive_maps_emit_a_synchronous_dispatch_and_leave_a_scalar_fallback() {
    let source = include_str!("../../../../examples/norito/benchmark/map.mkt");
    let p = program(source);
    let release = emit_c(&p, Mode::Release).unwrap();
    assert!(release.contains("dispatch_apply_f(chunks,"));
    assert!(release.contains("mk_parallel_apply(out, in, count,"));
    assert!(release.contains("if (mk_interleave64) for (; count - i >= 8; i += 8)"));
    assert!(release.contains("for (; i < count; ++i)"));
    assert!(implementation(&release, &p, "mix").contains("&& mk_bulk_map64_"));
}
