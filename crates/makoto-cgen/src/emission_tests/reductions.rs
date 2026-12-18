use super::{implementation, program};
use crate::{Mode, emit_c};

#[test]
fn contiguous_reductions_keep_bounds_and_overflow_on_the_scalar_path() {
    const SOURCE: &str = r#"
        fn weighted(data: &[u16], from: usize, until: usize, offset: usize) -> u64 {
            let mut tally = 3u64;
            let mut i = from;
            while i < until decreases until - i {
                tally = tally *% 5 +% (data[i + offset] as u64);
                i += 1;
            }
            tally
        }
        fn sum(data: &[WORD], from: usize, until: usize, seed: u64) -> u64 {
            let mut total = seed;
            let mut i = from;
            while i < until decreases until - i {
                total += data[i] as u64;
                i += 1;
            }
            total
        }
        fn main() {}
    "#;
    for (word, ty) in [("u8", "uint16_t"), ("u16", "uint32_t"), ("u32", "uint64_t")] {
        let p = program(&SOURCE.replace("WORD", word));
        let checked = emit_c(&p, Mode::Checked).unwrap();
        let sum = implementation(&checked, &p, "sum");
        let weighted = implementation(&checked, &p, "weighted");
        let guard = weighted
            .lines()
            .find(|line| line.contains("v2 <= v0->len - v3"))
            .unwrap();
        assert!(guard.contains("v3 <= v0->len"));
        assert!(weighted.contains("else {"));
        assert!(!weighted.contains("partial_sum"));
        assert!(sum.contains(&format!("{ty} partial_sum = 0;")));
        assert!(sum.contains("if (partial_sum > UINT64_MAX -"));
        assert!(sum.lines().any(|line| line.ends_with(", 101);")));
        assert!(sum.lines().any(|line| line.ends_with(", 102);")));
        let release = emit_c(&p, Mode::Release).unwrap();
        let sum = implementation(&release, &p, "sum");
        assert_eq!(sum.contains("partial_sum"), word != "u32");
        assert!(!sum.contains("UINT64_MAX -"));
    }

    let changing = SOURCE.replace("data[i + offset]", "data[i + (tally as% usize)]");
    let p = program(&changing.replace("WORD", "u16"));
    let c = emit_c(&p, Mode::Checked).unwrap();
    assert!(!implementation(&c, &p, "weighted").contains("v2 <= v0->len"));
}

#[test]
fn fixed_prefix_sums_guard_the_extent_and_preserve_scalar_faults() {
    const SOURCE: &str = r#"
        fn sum(data: &[WORD; 4093], from: usize, until: usize, seed: u64) -> u64 {
            let mut total = seed;
            let mut i = from;
            while i < until decreases until - i {
                total += data[i] as u64;
                i += 1;
            }
            total
        }
        fn main() {}
    "#;
    for word in ["u8", "u16", "u32"] {
        let p = program(&SOURCE.replace("WORD", word));
        let checked = emit_c(&p, Mode::Checked).unwrap();
        let sum = implementation(&checked, &p, "sum");
        let (fast, fallback) = sum.split_once("else {").unwrap();
        assert!(fast.contains("v2 <= UINT64_C(4093)"));
        assert!(fast.contains("if (partial_sum > UINT64_MAX -"));
        assert!(!fast.contains(", 101);"));
        assert!(fallback.contains(", 101);") && fallback.contains(", 102);"));
        assert!(!fallback.contains("partial_sum"));
        let release = emit_c(&p, Mode::Release).unwrap();
        let (fast, fallback) = implementation(&release, &p, "sum")
            .split_once("else {")
            .unwrap();
        assert_eq!(fast.contains("partial_sum"), word != "u32");
        assert!(!fast.contains("% UINT64_C(4093)"));
        assert!(fallback.contains("% UINT64_C(4093)"));
    }
    // A negative element could cancel a positive element or fault at the cast.
    for word in ["i8", "i16", "i32"] {
        let p = program(&SOURCE.replace("WORD", word));
        let checked = emit_c(&p, Mode::Checked).unwrap();
        assert!(!implementation(&checked, &p, "sum").contains("partial_sum"));
    }
    for n in ["0", "128"] {
        let p = program(&SOURCE.replace("WORD", "u8").replace("4093", n));
        let checked = emit_c(&p, Mode::Checked).unwrap();
        let sum = implementation(&checked, &p, "sum");
        assert!(!sum.contains("partial_sum") && !sum.contains("else {"));
    }
}

#[test]
fn a_signed_counter_keeps_operand_order_and_uses_room_above_the_seed() {
    const SOURCE: &str = r#"
        fn tally(data: &[WORD], from: usize, until: usize, needle: WORD, seed: i16) -> i16 {
            let mut n = seed;
            let mut i = from;
            while i < until decreases until - i {
                if needle < data[i] { n += 1; }
                i += 1;
            }
            n
        }
        fn main() {}
    "#;
    for (word, bits) in [("i8", 8), ("i16", 16), ("i32", 32)] {
        let p = program(&SOURCE.replace("WORD", word));
        let c = emit_c(&p, Mode::Checked).unwrap();
        let body = implementation(&c, &p, "tally");
        let group = body
            .lines()
            .find(|line| line.contains("matches +="))
            .unwrap();
        let data = group.find("data[").unwrap();
        assert!(group.find("v3").unwrap() < data, "{group}");
        assert!(body.contains(&format!("uint{bits}_t matches = 0;")));
        assert!(body.contains("(uint16_t)(UINT64_C(32767) -"));
        assert!(body.contains("v2 <= (*v0).len"));
        assert!(body.lines().any(|line| line.ends_with(", 102);")));
    }
    let source = SOURCE.replace("WORD", "i16").replace("n += 1;", "n += 2;");
    let p = program(&source);
    let c = emit_c(&p, Mode::Checked).unwrap();
    assert!(!implementation(&c, &p, "tally").contains("matches +="));
}

#[test]
fn comparisons_keep_the_scalar_first_index_for_variable_results() {
    const SOURCE: &str = r#"
        struct Span { offset: usize }
        fn first(left: &[WORD], right: &[WORD], span: Span, low: usize, high: usize) -> usize {
            let mut i = low;
            while i < high decreases high - i {
                if left[span.offset + i] != right[i] { return RESULT; }
                i += 1;
            }
            i
        }
        fn main() {}
    "#;
    for (word, result, marker) in [
        ("u8", "999", "if (different) return UINT64_C(999);"),
        ("u8", "i", "if (different) break;"),
        ("u16", "999", "if (different) return UINT64_C(999);"),
        ("u32", "i", "if (different) break;"),
    ] {
        let p = program(&SOURCE.replace("WORD", word).replace("RESULT", result));
        let c = emit_c(&p, Mode::Checked).unwrap();
        let body = implementation(&c, &p, "first");
        assert!(body.contains(marker), "{word} {result}: {body}");
        assert!(body.contains("v4 <= (*v0).len - v2.f0"), "{body}");
        assert!(body.contains("v4 <= (*v1).len"), "{body}");
        assert!(body.contains("for (;;)"));
        if word != "u8" || result == "i" {
            assert!(body.find(", 101);").unwrap() < body.find("uint64_t different").unwrap());
        }
    }
    let source = SOURCE
        .replace("WORD", "u8")
        .replace("RESULT", "i")
        .replace("right[i]", "right[low]");
    let p = program(&source);
    assert!(
        !emit_c(&p, Mode::Checked)
            .unwrap()
            .contains("uint64_t different")
    );
}

#[test]
fn delimiter_and_threshold_scans_encode_the_predicate_without_skipping_the_tail() {
    const SEARCH: &str = r#"
        fn find(data: &[WORD], start: usize, limit: usize, needle: WORD) -> usize {
            let mut i = start;
            while i < limit decreases limit - i {
                if data[i] PRED needle { return i; }
                i += 1;
            }
            i
        }
        fn main() {}
    "#;
    for (word, pred, marker) in [
        ("u8", "==", "words[j] ^= delimiter"),
        ("u8", "!=", "words[j] ^= delimiter"),
        ("u16", "==", "word_hit |="),
        ("u64", "!=", "word_hit |="),
    ] {
        let p = program(&SEARCH.replace("WORD", word).replace("PRED", pred));
        let c = emit_c(&p, Mode::Checked).unwrap();
        let body = implementation(&c, &p, "find");
        assert!(body.contains(marker), "{body}");
        assert!(body.contains("v2 <= v0->len"), "{body}");
        assert!(body.contains("for (;;)"));
    }
    const THRESHOLD: &str = r#"
        fn fold(data: &[u8], start: usize, end: usize) -> u64 {
            let mut i = start;
            let mut state = 1u64;
            while i < end decreases end - i {
                let byte = data[i];
                i += 1;
                if byte PRED { state = state *% 17 +% (i as u64); }
            }
            state
        }
        fn main() {}
    "#;
    for (pred, marker) in [
        ("> 127", "words[0] | words[1]"),
        ("<= 127", "~(words[0] & words[1])"),
        ("!= 21", "words[0] ^ UINT64_C(1519143629599610133)"),
    ] {
        let p = program(&THRESHOLD.replace("PRED", pred));
        let c = emit_c(&p, Mode::Checked).unwrap();
        let body = implementation(&c, &p, "fold");
        assert!(body.contains(marker), "{pred}: {body}");
        assert!(body.contains("uint64_t words[2]") && body.contains("uint64_t words[8]"));
        assert!(body.find("for (;;)").unwrap() < body.find("__builtin_memcpy(words,").unwrap());
    }
}
