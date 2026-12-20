use super::{core02::native, function, implementation, program};
use crate::{emit_c, emit_library_pair, Mode};

const SOURCE: &str = r#"
pub fn rank(x: &[u8], y: &[u8]) -> u8 {
    let mut at = 0usize;
    while at < x.len() && at < y.len() decreases x.len() - at {
        if x[at] < y[at] { return 0; }
        if x[at] > y[at] { return 2; }
        at += 1;
    }
    if at < x.len() { return 2; }
    if at < y.len() { return 0; }
    1
}
fn main() {}
"#;

#[test]
fn only_the_complete_unsigned_order_in_a_release_library_is_replaced() {
    let modules = ["main".into()].into();
    let p = program(SOURCE);
    let (checked, header) = emit_library_pair(&p, Mode::Checked, &modules).unwrap();
    let (release, release_header) = emit_library_pair(&p, Mode::Release, &modules).unwrap();
    assert_eq!(header, release_header);
    assert!(implementation(&release, &p, "rank").contains("memcmp("));
    assert!(!implementation(&checked, &p, "rank").contains("memcmp("));
    assert!(!emit_c(&p, Mode::Release).unwrap().contains("memcmp("));
    for (from, to) in [
        ("[u8]", "[i8]"),
        ("0usize", "1usize"),
        ("&&", "||"),
        ("&& at < y.len()", "&& at < x.len()"),
        ("x[at] <", "y[at] <"),
        ("y[at]", "y[0]"),
        ("< y[at]", "<= y[at]"),
        ("> y[at]", "!= y[at]"),
        ("return 0;", "return 1;"),
        ("at += 1;", "at += 2;"),
        ("at += 1;", "let extra = x[at + 1]; at += 1;"),
        ("if at < x.len()", "if at < y.len()"),
        ("if at < y.len() { return 0;", "if at < y.len() { return 2;"),
        ("    1\n", "    0\n"),
    ] {
        let changed = program(&SOURCE.replace(from, to));
        let (c, _) = emit_library_pair(&changed, Mode::Release, &modules).unwrap();
        assert!(
            !implementation(&c, &changed, "rank").contains("memcmp("),
            "{from} -> {to}"
        );
    }
}

#[test]
fn native_byte_order_handles_prefixes_misalignment_and_overlapping_chunks() {
    let p = program(SOURCE);
    let (mut c, _) = emit_library_pair(&p, Mode::Release, &["main".into()].into()).unwrap();
    c.push_str(&format!("\n#define RANK mk_fn{}\n", function(&p, "rank").0));
    c.push_str(
        r#"
static void check(mk_slice_uint8_t a, mk_slice_uint8_t b) {
    uint8_t want = a.len < b.len ? 0 : a.len > b.len ? 2 : 1;
    for (size_t i = 0; i < a.len && i < b.len; i++) {
        if (a.data[i] != b.data[i]) {
            want = a.data[i] < b.data[i] ? 0 : 2;
            break;
        }
    }
    if (RANK(&a, &b) != want || RANK(&b, &a) != 2 - want) abort();
}
int main(void) {
    uint8_t x[721] = {0}, y[723] = {0};
    for (size_t n = 0; n <= 720; n++) {
        mk_slice_uint8_t a = {n ? x + 1 : NULL, n}, b = {n ? y + 3 : NULL, n};
        check(a, b);
        check(a, (mk_slice_uint8_t){n ? x : NULL, n});
        if (!n) continue;
        check(a, (mk_slice_uint8_t){n == 1 ? NULL : y + 3, n - 1});
        for (size_t j = 0; j < n; j++) {
            a.data[j] = 127;
            b.data[j] = 255;
            if (j + 1 < n) a.data[j + 1] = 255;
            check(a, b);
            a.data[j] = b.data[j] = 0;
            if (j + 1 < n) a.data[j + 1] = 0;
        }
    }
    return 0;
}
"#,
    );
    for sanitize in [false, cfg!(unix)] {
        let run = native(&c, &[], sanitize);
        assert!(
            run.status.success(),
            "{}",
            String::from_utf8_lossy(&run.stderr)
        );
    }
}
