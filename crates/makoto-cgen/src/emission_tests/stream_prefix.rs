//! Loops over two byte streams that skip their common prefix in release libraries.
use super::{core02::native, function, implementation};
use crate::{LibraryBundle, Mode, emit_library_bundle, target::Target};
use makoto_core::Program;

const PREFIX: &str = "makoto_x10_6367656e2d7465737473_4main_shape";
const HELPERS: [&str; 3] = ["mk_order_bytes(", "mk_same_bytes(", "mk_shared_bytes("];

/// Every shape has one signature so that a single driver covers all of them.
fn shape(body: &str) -> String {
    format!(
        "pub fn shape(p: &[u8], a: usize, m: usize, b: usize, n: usize) -> usize {{\n{body}\n}}\nfn main() {{}}\n"
    )
}

fn program(source: &str) -> Program {
    makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2,
        &[("src/main.mkt", source.as_bytes())],
        &makoto_front::Options {
            package: "cgen-tests".into(),
            granted: None,
        },
        &[],
    )
    .unwrap_or_else(|diagnostics| panic!("{diagnostics:?}\n{source}"))
    .program
}

fn library(p: &Program, mode: Mode) -> LibraryBundle {
    emit_library_bundle(p, mode, &["main".into()].into(), Target::Portable).unwrap()
}

const ORDER: &str = "
    let mut i = 0usize;
    while i < m && i < n decreases m - i {
        if p[a + i] < p[b + i] { return 0; }
        if p[a + i] > p[b + i] { return 2; }
        i += 1;
    }
    if i < m { return 2; }
    if i < n { return 0; }
    1";

const SHARED: &str = "
    let mut i = 0usize;
    while i < m && i < n decreases m - i {
        if p[a + i] != p[b + i] { return i; }
        i += 1;
    }
    i";

const POSITIVE: [(&str, &str, &str); 18] = [
    ("order", "mk_order_bytes(", ORDER),
    ("position", "mk_shared_bytes(", SHARED),
    (
        "equality",
        "mk_same_bytes(",
        "if m != n { return 0; }
        let mut i = 0usize;
        while i < n decreases n - i {
            if p[b + i] != p[a + i] { return 0; }
            i += 1;
        }
        1",
    ),
    (
        "bytes in the head",
        "mk_shared_bytes(",
        "let mut i = 0usize;
        while i < n && i < m && p[a + i] == p[b + i] decreases n - i { i += 1; }
        i",
    ),
    (
        "one cursor per stream",
        "mk_order_bytes(",
        "let mut x = a;
        let mut y = b;
        let x_end = a +% m;
        let y_end = b +% n;
        while x < x_end && y_end > y decreases x_end - x {
            if p[x] == p[y] { x += 1; y += 1; } else {
                if p[y] > p[x] { return 0; }
                return 2;
            }
        }
        x +% y",
    ),
    (
        "remaining count",
        "mk_shared_bytes(",
        "let mut x = a;
        let mut y = b;
        let mut left = n;
        while left > 0 decreases left {
            if p[x] != p[y] { return left; }
            x += 1;
            y += 1;
            left -= 1;
        }
        x -% y",
    ),
    (
        "offsets computed in the loop",
        "mk_order_bytes(",
        "let mut i = 0usize;
        while i < n decreases n - i {
            let row = a + 3;
            let x = p[row + i];
            let y = p[i + b * 1 + 2];
            if x >= y { if x != y { return 7; } } else { return 3; }
            i += 1;
        }
        i + 100",
    ),
    (
        "widened bytes and offsets",
        "mk_order_bytes(",
        "let start = (a % 65536) as u16;
        let mut i = 0usize;
        while i < n decreases n - i {
            let x = p[(start as usize) + i] as i32;
            let y = p[b + i] as i32;
            if x < y { return 0; }
            if y < x { return 2; }
            i += 1;
        }
        1",
    ),
    (
        "a returned comparison",
        "mk_shared_bytes(",
        "let mut i = 0usize;
        while i < n decreases n - i {
            let x = p[a + i];
            let y = p[b + i];
            if x != y { if x < 128 { return 5 + (x as usize); } return i; }
            i += 1;
        }
        1",
    ),
    (
        "a limit beside the streams",
        "mk_shared_bytes(",
        "let mut i = 0usize;
        while a + i < p.len() && b + i < p.len() && i < n decreases n - i {
            if p[a + i] != p[b + i] { return i; }
            i += 1;
        }
        i + 1000",
    ),
    (
        "break with a result",
        "mk_shared_bytes(",
        "let mut r = 1usize;
        let mut i = 0usize;
        while i < m && i < n decreases m - i {
            if p[a + i] != p[b + i] {
                if p[a + i] < p[b + i] { r = 0; } else { r = 2; }
                break;
            }
            i += 1;
        }
        r * 1000 + i",
    ),
    (
        "limits tested in the body",
        "mk_order_bytes(",
        "let mut i = 0usize;
        while i < m decreases m - i {
            if i >= n { break; }
            if p[a + i] < p[b + i] { return 0; }
            if p[a + i] > p[b + i] { return 2; }
            i += 1;
        }
        i + 10",
    ),
    (
        "continue on equality",
        "mk_order_bytes(",
        "let mut i = 0usize;
        while i < n decreases n - i {
            let x = p[a + i];
            let y = p[b + i];
            i += 1;
            if x == y { continue; }
            if x < y { return 0; }
            return 2;
        }
        1",
    ),
    (
        "a read beside the streams",
        "mk_shared_bytes(",
        "let mut i = 0usize;
        while i < m && i < n decreases m - i {
            let z = p[m + i];
            if p[a + i] != p[b + i] { return i; }
            i += 1;
        }
        i + 1000",
    ),
    (
        "a fixed read",
        "mk_order_bytes(",
        "let mut i = 0usize;
        while i < m && i < n decreases m - i {
            let z = p[n];
            if p[a + i] < p[b + i] { return 3; }
            if p[a + i] > p[b + i] { return 5; }
            i += 1;
        }
        i + 1000",
    ),
    // Either read alone can leave the slice. The skip must test both.
    (
        "two reads beside the streams",
        "mk_order_bytes(",
        "let mut i = 0usize;
        while i < m && i < n decreases m - i {
            let y = p[n];
            let z = p[m + i];
            if p[a + i] < p[b + i] { return 3; }
            if p[a + i] > p[b + i] { return 5; }
            i += 1;
        }
        i + 1000",
    ),
    (
        "a read only at the difference",
        "mk_shared_bytes(",
        "let mut i = 0usize;
        while i < m && i < n decreases m - i {
            if p[a + i] != p[b + i] { let z = p[m + n]; return 5; }
            i += 1;
        }
        i + 1000",
    ),
    (
        "a division only at the difference",
        "mk_shared_bytes(",
        "let mut i = 0usize;
        while i < m && i < n decreases m - i {
            if p[a + i] != p[b + i] { let z = i / (m - n); return 5; }
            i += 1;
        }
        i + 1000",
    ),
];

#[test]
fn equal_iterations_that_only_advance_become_word_comparisons() {
    for (name, helper, body) in POSITIVE {
        let p = program(&shape(body));
        let release = library(&p, Mode::Release);
        let c = implementation(&release.source, &p, "shape");
        assert!(c.contains(helper), "{name}\n{c}");
        assert!(
            c.contains("for (;;)"),
            "{name}: the original loop must follow\n{c}"
        );
        assert!(
            release
                .rust_inline
                .get(PREFIX)
                .is_none_or(|r| r.contains("let shared = ")),
            "{name}"
        );
        // Checked builds keep every fault. Executables keep their fixed preludes.
        for other in [
            library(&p, Mode::Checked).source,
            crate::emit_c(&p, Mode::Release).unwrap(),
            crate::emit_c(&p, Mode::Checked).unwrap(),
        ] {
            assert!(HELPERS.iter().all(|h| !other.contains(h)), "{name}");
        }
    }
}

#[test]
fn a_loop_that_differs_in_meaning_is_not_skipped() {
    // Each change replaces text of the byte order or of the shared length.
    let edits: [(&str, &str, &str, &str); 21] = [
        ("a wider stride", ORDER, "i += 1", "i += 2"),
        ("a fixed right byte", ORDER, "p[b + i]", "p[b]"),
        ("a descending right stream", ORDER, "p[b + i]", "p[b - i]"),
        ("one stream", ORDER, "p[b + i]", "p[a + i]"),
        (
            "a greater byte continues",
            ORDER,
            "if p[a + i] > p[b + i] { return 2; }",
            "",
        ),
        (
            "a tested byte value",
            ORDER,
            "i += 1",
            "if p[a + i] == 0 { return 1; } i += 1",
        ),
        (
            "a third stream",
            ORDER,
            "i += 1",
            "if p[a + i] != p[m + i] { return 1; } i += 1",
        ),
        ("an inclusive limit", ORDER, "i < m && i < n", "i <= n"),
        (
            "a limit that also moves",
            SHARED,
            "i += 1",
            "i += 1; end -= 1",
        ),
        (
            "an unequal byte that continues",
            SHARED,
            "return i;",
            "c += 1;",
        ),
        (
            "a carried accumulator",
            SHARED,
            "i += 1",
            "c = c +% (p[a + i] as usize); i += 1",
        ),
        (
            "a carried byte",
            SHARED,
            "i += 1",
            "last = p[a + i]; i += 1",
        ),
        (
            "a call that sees the cursor",
            SHARED,
            "i += 1",
            "seen(&mut c); i += 1",
        ),
        (
            "no limit on the equal bytes",
            SHARED,
            "i < m && i < n",
            "p[a + i] == p[b + i]",
        ),
        // The skip would pass over a fault of these iterations.
        (
            "a read at each other byte",
            SHARED,
            "i += 1",
            "let z = p[2 * i]; i += 1",
        ),
        (
            "a read of falling bytes",
            SHARED,
            "i += 1",
            "let z = p[m - i]; i += 1",
        ),
        (
            "a read at a loaded subscript",
            SHARED,
            "i += 1",
            "let z = p[p[a + i] as usize]; i += 1",
        ),
        (
            "a variable divisor",
            SHARED,
            "i += 1",
            "let z = m / n; i += 1",
        ),
        (
            "a variable shift",
            SHARED,
            "i += 1",
            "let z = m >> ((n % 64) as u32); i += 1",
        ),
        // A sum modulo 2^64 is not the exact value of these limits.
        (
            "a limit below an exact difference",
            SHARED,
            "i < m && i < n",
            "(i as BigInt) < (n as BigInt) - (m as BigInt)",
        ),
        (
            "an exact sum below a limit",
            ORDER,
            "i < m && i < n",
            "i < m && (i as BigUint) + (a as BigUint) < (n as BigUint)",
        ),
    ];
    let mut cases: Vec<(&str, String)> = edits
        .iter()
        .map(|(name, body, from, to)| {
            assert!(body.contains(from), "{name}");
            let state = "let mut c = 0usize; let mut last = 0u8; let mut end = m;";
            let body = format!(
                "{state}{}\n+% c +% (last as usize) +% end",
                body.replace(from, to)
            );
            (*name, body.replace("i < m && i < n", "i < end && i < n"))
        })
        .collect();
    cases.push((
        "a 32-bit cursor",
        "let mut i = 0u32; let end = (n % 4096) as u32;
        while i < end decreases end - i {
            if p[a + (i as usize)] != p[b + (i as usize)] { return 0; }
            i += 1;
        }
        1"
        .into(),
    ));
    for (name, body) in &cases {
        let source = format!("fn seen(x: &mut usize) {{ x = 3; }}\n{}", shape(body));
        let p = program(&source);
        let release = library(&p, Mode::Release);
        assert!(
            HELPERS.iter().all(|h| !release.source.contains(h)),
            "{name}\n{}",
            release.source
        );
        assert!(
            release
                .rust_inline
                .values()
                .all(|r| !r.contains("let shared = ")),
            "{name}"
        );
    }
    // Signed bytes have another order, and wider elements another stride.
    for element in ["i8", "u16", "bool"] {
        let body = SHARED.replace("p[a + i] != p[b + i]", "!(p[a + i] == p[b + i])");
        let p = program(&shape(&body).replace("[u8]", &format!("[{element}]")));
        let release = library(&p, Mode::Release).source;
        assert!(HELPERS.iter().all(|h| !release.contains(h)), "{element}");
    }
}

/// Lengths around each helper's word boundaries, few distinct bytes so that prefixes match,
/// zero and high bytes, overlapping and identical ranges, and offsets that wrap or leave
/// the slice. A stream length stays small enough for the original out-of-range loop.
const DRIVER: &str = r#"
static uint64_t state = 88172645463325252u;
static uint64_t next(uint64_t n) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return state % n;
}
int main(void) {
    static const uint8_t bytes[] = {0, 1, 127, 128, 255};
    uint64_t hash = 1469598103934665603u;
    for (unsigned round = 0; round < 60000; round++) {
        const uint64_t len = next(round % 8 ? 80 : 400);
        // An empty slice still has one readable byte, which the original loop loads
        // when a caller breaks its contract.
        uint8_t *data = calloc(len ? len : 1, 1);
        const unsigned change = round % 5 ? 64 : 3, half = (unsigned)next(len / 2 + 1);
        for (uint64_t i = 0; i < len; i++)
            data[i] = i >= half && half && next(change) ? data[i - half] : bytes[next(5)];
        mk_slice_uint8_t page = {data, len};
        uint64_t a = next(len + 1), b = round % 3 ? a + half : next(len + 1);
        uint64_t m = next(len - a + 1), n = round % 4 ? m : next(len + 1);
        if (b <= len && n > len - b) n = len - b;
        switch (round % 32) {
            case 1: a = len; break;
            case 2: b = len + next(3); break;
            case 3: a = UINT64_MAX - next(4); break;
            case 4: b = UINT64_MAX - next(40); break;
            case 5: m += next(9); n += next(9); break;
            case 6: b = a; break;
        }
        hash = (hash ^ SHAPE(&page, a, m, b, n)) * 1099511628211u;
        if (round % 97 == 0) printf("%u %llu\n", round, (unsigned long long)hash);
        free(data);
    }
    printf("%llu\n", (unsigned long long)hash);
    return 0;
}
"#;

/// The function owns a big integer, which each return has to release.
const MANAGED: &str = "
    let big = (m as BigUint) * 340282366920938463463374607431768211457BigUint;
    let mut i = 0usize;
    while i < m && i < n decreases m - i {
        if p[a + i] < p[b + i] { return 3; }
        if p[a + i] > p[b + i] { return 5; }
        i += 1;
    }
    (big % 1000003BigUint) as usize";

#[test]
fn a_skip_does_not_bypass_the_release_of_big_integers() {
    let p = program(&shape(MANAGED));
    let source = library(&p, Mode::Release).source;
    let c = implementation(&source, &p, "shape");
    assert!(c.contains("mk_shared_bytes("), "{c}");
    assert!(c.contains("mk_big_release("), "{c}");
    // The one exit that releases the local is the only way out.
    let returns: Vec<_> = c.lines().filter(|l| l.contains("return")).collect();
    assert_eq!(returns, ["    return mk_result;"], "{c}");
    matches_the_original_loop("big integer", MANAGED);
}

#[test]
fn native_results_match_the_original_loop_inside_and_outside_the_slice() {
    for (name, _, body) in POSITIVE {
        matches_the_original_loop(name, body);
    }
}

fn matches_the_original_loop(name: &str, body: &str) {
    let p = program(&shape(body));
    let c = library(&p, Mode::Release).source;
    let id = function(&p, "shape").0;
    let guarded = c.matches("if (shared").count();
    assert_eq!(guarded, 1, "{name}");
    let original = c.replace("if (shared", "if (0 && shared");
    let driver = DRIVER.replace("SHAPE", &format!("mk_fn{id}"));
    let run = |c: &str, sanitize| {
        let out = native(&format!("{c}{driver}"), &[], sanitize);
        assert!(
            out.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        out.stdout
    };
    let expected = run(&original, false);
    assert!(!expected.is_empty());
    for sanitize in [false, cfg!(unix)] {
        assert!(
            run(&c, sanitize) == expected,
            "{name}, sanitized: {sanitize}"
        );
    }
}

#[test]
fn exact_limits_end_the_loop_at_their_exact_value() {
    // The skip once took the limits of these loops modulo 2^64.
    let p = program(
        "pub fn below(a: &[u8], b: &[u8], n: usize, k: usize) -> usize {
            let mut i = 0usize;
            while i < a.len() && i < b.len() && (i as BigInt) < (n as BigInt) - (k as BigInt)
                decreases a.len() - i
            {
                if a[i] != b[i] { return i; }
                i += 1;
            }
            i
        }
        pub fn above(a: &[u8], b: &[u8], start: usize, n: usize, k: usize) -> usize {
            let mut i = start;
            while i < a.len() && i < b.len() && (i as BigUint) + (k as BigUint) < (n as BigUint)
                decreases a.len() - i
            {
                if a[i] != b[i] { return i; }
                i += 1;
            }
            i
        }
        fn main() {}",
    );
    let release = library(&p, Mode::Release);
    let driver = r#"
static const uint64_t some[] = {0, 1, 2, 3, 5, 20, 39, 40, 41, UINT64_C(1) << 63, UINT64_MAX - 3, UINT64_MAX};
int main(void) {
    uint8_t x[40] = {0}, y[40] = {0};
    mk_slice_uint8_t a = {x, 40}, b = {y, 40};
    const unsigned count = sizeof some / sizeof *some;
    for (unsigned at = 0; at <= 40; at += 5) {
        if (at < 40) y[at] = 1;
        for (unsigned s = 0; s < count; s++) for (unsigned i = 0; i < count; i++) for (unsigned j = 0; j < count; j++) {
            const uint64_t start = some[s], n = some[i], k = some[j];
            uint64_t below = 0, above = start;
            while (below < 40 && n > k && below < n - k && x[below] == y[below]) below++;
            while (above < 40 && n > k && above < n - k && x[above] == y[above]) above++;
            if (BELOW(&a, &b, n, k) != below) return 1;
            if (ABOVE(&a, &b, start, n, k) != above) return 2;
        }
        if (at < 40) y[at] = 0;
    }
    return 0;
}
"#
    .replace("BELOW", &format!("mk_fn{}", function(&p, "below").0))
    .replace("ABOVE", &format!("mk_fn{}", function(&p, "above").0));
    for sanitize in [false, cfg!(unix)] {
        let out = native(&format!("{}{driver}", release.source), &[], sanitize);
        assert!(out.status.success(), "{:?}", out.status);
    }
}

/// The same inline Rust, which never takes the skip. The count and the replacement use one
/// text. Otherwise a change of the emitted code could leave the copy as it was, and the tests
/// below would compare a function with itself.
fn without_skip(name: &str, rust: &str) -> String {
    let skip = "if let Some((a, b)) = ranges {";
    assert_eq!(rust.matches(skip).count(), 1, "{name}\n{rust}");
    rust.replace(
        skip,
        "if let Some((a, b)) = ranges.filter(|_| usize::MAX == 0) {",
    )
}

#[test]
fn inline_rust_reads_a_limit_through_a_reference() {
    let shapes = [
        (
            "a limit",
            "usize",
            "i < limit && i < a.len() && i < b.len()",
            "a[i]",
        ),
        (
            "a longer limit",
            "usize",
            "i < limit +% 3 && i < a.len() && i < b.len()",
            "a[i]",
        ),
        (
            "a scaled limit",
            "usize",
            "i < limit *% 2 && i < a.len() && i < b.len()",
            "a[i]",
        ),
        (
            "a limit to subtract",
            "usize",
            "i < 9 -% limit && i < a.len() && i < b.len()",
            "a[i]",
        ),
        (
            "a narrow limit",
            "u32",
            "i < (limit as usize) && i < a.len() && i < b.len()",
            "a[i]",
        ),
        ("an offset", "usize", "i < b.len()", "a[limit +% i]"),
    ];
    let mut modules = String::new();
    let mut calls = String::new();
    for (i, (name, ty, head, left)) in shapes.into_iter().enumerate() {
        let p = program(&format!(
            "pub fn shape(a: &[u8], b: &[u8], limit: &mut {ty}) -> usize {{
                let mut i = 0usize;
                while {head} decreases b.len() - i {{
                    if {left} != b[i] {{ return i; }}
                    i += 1;
                }}
                limit = (i % 100) as {ty};
                i + 100
            }}
            fn main() {{}}"
        ));
        let release = library(&p, Mode::Release);
        let rust = &release.rust_inline[PREFIX];
        let original = without_skip(name, rust);
        modules.push_str(&format!(
            "mod fast{i} {{\n{rust}\n}}\nmod slow{i} {{\n{original}\n}}\n"
        ));
        calls.push_str(&format!(
            "{{
                let run = |f: fn(&[u8], &[u8], &mut {ty}) -> usize| {{
                    let mut limit = limit as {ty};
                    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(&a, &b, &mut limit)));
                    (result.ok(), limit)
                }};
                assert_eq!(run(fast{i}::{PREFIX}), run(slow{i}::{PREFIX}), \"{name}: {{limit}} {{a:?}} {{b:?}}\");
            }}\n"
        ));
    }
    super::rust_inline::run(
        "stream-reference",
        &format!(
            "{modules}
fn main() {{
    std::panic::set_hook(Box::new(|_| {{}}));
    for len in 0..40usize {{
        for at in 0..=len {{
            for limit in [0, 1, 2, 7, 9, 20, 39, 40, usize::MAX - 2, usize::MAX] {{
                let a = vec![0u8; len];
                let mut b = vec![0u8; 30];
                if at < 30 {{ b[at] = 1; }}
                {calls}
            }}
        }}
    }}
}}"
        ),
    );
}

#[test]
fn inline_rust_results_and_panics_match_the_original_loop() {
    let mut modules = String::new();
    let mut table = String::new();
    for (i, (name, _, body)) in POSITIVE.iter().enumerate() {
        let release = library(&program(&shape(body)), Mode::Release);
        let Some(rust) = release.rust_inline.get(PREFIX) else {
            continue;
        };
        let original = without_skip(name, rust);
        modules.push_str(&format!(
            "mod fast{i} {{\n{rust}\n}}\nmod slow{i} {{\n{original}\n}}\n"
        ));
        table.push_str(&format!(
            "({name:?}, fast{i}::{PREFIX}, slow{i}::{PREFIX}),\n"
        ));
    }
    assert!(table.lines().count() >= 14, "{table}");
    super::rust_inline::run(
        "stream-prefix",
        &format!(
            r#"{modules}
type Shape = fn(&[u8], usize, usize, usize, usize) -> usize;
fn main() {{
    std::panic::set_hook(Box::new(|_| {{}}));
    let shapes: &[(&str, Shape, Shape)] = &[{table}];
    let mut state = 88172645463325252u64;
    let mut next = |n: usize| {{
        state ^= state << 13; state ^= state >> 7; state ^= state << 17;
        (state % n as u64) as usize
    }};
    let mut panics = 0;
    for round in 0..40_000usize {{
        let len = next(if round % 8 != 0 {{ 80 }} else {{ 400 }});
        let half = next(len / 2 + 1);
        let change = if round % 5 != 0 {{ 64 }} else {{ 3 }};
        let mut data = Vec::new();
        for i in 0..len {{
            let byte = if i >= half && half != 0 && next(change) != 0 {{ data[i - half] }} else {{ [0, 1, 127, 128, 255][next(5)] }};
            data.push(byte);
        }}
        let (mut a, m) = (next(len + 1), next(len + 1));
        let mut b = if round % 3 != 0 {{ a + half }} else {{ next(len + 1) }};
        let (mut m, mut n) = (m.min(len - a), if round % 4 != 0 {{ m }} else {{ next(len + 1) }});
        if b <= len {{ n = n.min(len - b); }}
        match round % 32 {{
            1 => a = len,
            2 => b = len + next(3),
            3 => a = usize::MAX - next(4),
            4 => b = usize::MAX - next(40),
            5 => {{ m += next(9); n += next(9); }}
            6 => b = a,
            _ => {{}}
        }}
        for (name, fast, slow) in shapes {{
            let call = |f: &Shape| std::panic::catch_unwind(|| f(&data, a, m, b, n)).ok();
            let expected = call(slow);
            panics += usize::from(expected.is_none());
            assert_eq!(call(fast), expected, "{{name}} {{data:?}} {{a}} {{m}} {{b}} {{n}}");
        }}
    }}
    assert!(panics > 100);
}}
"#
        ),
    );
}
