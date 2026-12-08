use super::{implementation, program};
use crate::{Mode, emit_c};
use std::fmt::Write;

fn crc_table() -> String {
    let mut words = String::new();
    for i in 0..16u64 {
        let mut remainder = i;
        for _ in 0..4 {
            remainder =
                (remainder >> 1) ^ (0xc96c_5795_d787_0f42 & 0u64.wrapping_sub(remainder & 1));
        }
        write!(words, "{remainder}, ").unwrap();
    }
    words
}

const CODEC: &str = r#"
    fn sum(data: &[u8], start: usize, end: usize) -> u64 {
        let table: [u64; 16] = [TABLE];
        let mut crc = u64::MAX;
        let mut i = start;
        while i < end decreases end - i {
            crc ^= data[i] as u64;
            crc = (crc >> 4) ^ table[(crc & 15) as usize];
            crc = (crc >> 4) ^ table[(crc & 15) as usize];
            i += 1;
        }
        !crc
    }
    fn move_suffix(output: &mut [u8], input: &[u8], n: usize) {
        let mut i = 0usize;
        while i < n decreases n - i {
            output[i + 3] = input[i];
            i += 1;
        }
    }
    fn stage(output: &mut [u8], input: &[u8], n: usize) {
        output[0] = 1;
        move_suffix(&mut output, &input, n);
    }
    fn shift(output: &mut [u8], n: usize) {
        let mut i = n;
        while i > 0 decreases i {
            i -= 1;
            output[i + 4] = output[i + 3];
        }
    }
    fn finish(output: &mut [u8], n: usize, use_suffix: bool) -> u64 {
        if !use_suffix { return 9; }
        let crc = sum(&output, 0, n + 4);
        output[0] ^= 1;
        crc
    }
    fn packet(output: &mut [u8], input: &[u8], n: usize, use_suffix: bool) -> u64 {
        stage(&mut output, &input, n);
        shift(&mut output, n);
        finish(&mut output, n, use_suffix)
    }
    fn disjoint(output: &mut [u8], input: &[u8], returned: &[u8], n: usize) -> u64 {
        stage(&mut output, &input, n);
        sum(&returned, 0, n)
    }
    fn consecutive(data: &mut [u8], start: usize, end: usize, offset: usize, a: usize, b: usize) -> u64 {
        let mut i = start;
        while i < end decreases end - i {
            data[i + offset] = data[i];
            i += 1;
        }
        sum(&data, a, b)
    }
    fn main() {}
"#;

#[test]
fn crc_recognition_routes_a_deferred_suffix_only_to_its_matching_slice() {
    let source = CODEC.replace("TABLE", &crc_table());
    let p = program(&source);
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit_c(&p, mode).unwrap();
        let sum = implementation(&c, &p, "sum");
        assert!(sum.contains("if (v1 >= v2) return UINT64_C(0);"));
        assert!(sum.contains("if (v2 <= v0->len) return mk_crc64_xz("));
        let packet = implementation(&c, &p, "packet");
        let mut ordered = packet;
        for fragment in [
            "mk_pending_copy pair = {0};",
            "mk_pending_copy_",
            "mk_pending_read_",
            "mk_pending_read_",
            "mk_commit_copy(&pair);",
        ] {
            ordered = ordered
                .split_once(fragment)
                .unwrap_or_else(|| panic!("{fragment}: {packet}"))
                .1;
        }
        let disjoint = implementation(&c, &p, "disjoint");
        assert!(!disjoint.contains("mk_pending_copy"), "{disjoint}");
        let adjacent = implementation(&c, &p, "consecutive");
        assert!(adjacent.contains("&& mk_crc64_try_copy("), "{adjacent}");
        assert!(adjacent.contains("&& v2 == v5"), "{adjacent}");
        assert!(c.lines().any(|line| line.contains("&& mk_shift_pending(")));
    }

    for changed in [
        source.replacen("crc >> 4", "crc >> 3", 1),
        source.replacen("let mut crc = u64::MAX", "let mut crc = 0u64", 1),
        source.replacen("data[i] as u64", "data[start] as u64", 1),
    ] {
        let p = program(&changed);
        let c = emit_c(&p, Mode::Checked).unwrap();
        assert!(!c.contains("mk_pending_copy pair"));
        assert!(!c.contains("mk_crc64_try_copy"));
    }
}
