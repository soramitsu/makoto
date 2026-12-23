//! Slice checks that move from a release loop to its entry.
use super::{core02::native, function, implementation};
use crate::{Mode, emit_library_bundle, target::Target};
use makoto_core::Program;

/// Every shape writes or reads `out` at one place in its loop.
fn shape(body: &str) -> String {
    format!(
        "fn seen(x: &mut usize) {{ x = 3; }}
        pub fn shape(out: &mut [u32], x: &[u32], y: &[u32], a: usize, n: usize) -> usize {{\n{body}\n}}\nfn main() {{}}\n"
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

fn release(p: &Program) -> String {
    emit_library_bundle(p, Mode::Release, &["main".into()].into(), Target::Portable)
        .unwrap()
        .source
}

/// Whether the first version of the loop still checks the subscript of `out`.
fn checked(c: &str) -> bool {
    let first = c
        .split("for (;;)")
        .nth(1)
        .unwrap_or_else(|| panic!("no loop\n{c}"));
    first.contains("% ((*v0).len")
}

const FILTER: &str = "
    let mut i = 0usize;
    let mut k = a;
    while i < x.len() decreases x.len() - i {
        let v = x[i];
        if v >= 100 { out[k] = v; k += 1; }
        i += 1;
    }
    k";

const MERGE: &str = "
    let mut i = 0usize;
    let mut j = 0usize;
    let mut k = 0usize;
    while i < x.len() && j < y.len() decreases (x.len() - i) + (y.len() - j) {
        if x[i] <= y[j] { out[k] = x[i]; i += 1; } else { out[k] = y[j]; j += 1; }
        k += 1;
    }
    k";

const SEARCH: &str = "
    let mut lo = a;
    let mut hi = n;
    while lo < hi decreases hi - lo {
        let mid = lo + (hi - lo) / 2;
        if out[mid] < 100 { lo = mid + 1; } else { hi = mid; }
    }
    lo";

const POSITIVE: [(&str, &str); 6] = [
    ("filter", FILTER),
    ("merge", MERGE),
    ("binary search", SEARCH),
    (
        "intersection",
        "let mut i = 0usize;
        let mut j = 0usize;
        let mut k = 0usize;
        while i < x.len() && j < y.len() decreases (x.len() - i) + (y.len() - j) {
            let v = x[i];
            let w = y[j];
            if v == w { out[k] = v; k += 1; }
            if v <= w { i += 1; }
            if w <= v { j += 1; }
        }
        k",
    ),
    (
        "search over records",
        "let mut lo = 0usize;
        let mut hi = n;
        while lo < hi decreases hi - lo {
            let mid = lo + (hi - lo) / 2;
            if out[a + mid * 3 + 1] < 100 { lo = mid + 1; } else { hi = mid; }
        }
        lo",
    ),
    (
        "a loop that returns",
        "let mut i = 0usize;
        let mut k = 0usize;
        while i < x.len() decreases x.len() - i {
            let v = x[i];
            if v == 7 { return k; }
            if v != 9 { out[k + a] = v; k += 1; }
            i += 1;
        }
        1000 + k",
    ),
];

#[test]
fn cursors_that_the_head_bounds_are_checked_once() {
    for (name, body) in POSITIVE {
        let p = program(&shape(body));
        let c = implementation(&release(&p), &p, "shape").to_owned();
        assert!(!checked(&c), "{name}\n{c}");
        // An entry that does not establish the bounds runs the original loop.
        assert!(
            checked(&c[c.find("else").expect("fallback")..]),
            "{name}\n{c}"
        );
    }
    // A checked build reports the exact subscript that fails.
    let p = program(&shape(MERGE));
    let c = emit_library_bundle(&p, Mode::Checked, &["main".into()].into(), Target::Portable)
        .unwrap()
        .source;
    assert_eq!(
        implementation(&c, &p, "shape").matches("for (;;)").count(),
        1
    );
}

/// The processor predicts the checks of these subscripts. An entry test for a second loop
/// version made short scans slower and long ones no faster.
const PREDICTED: [(&str, &str); 2] = [
    (
        "a cursor that advances by a loaded amount",
        "let mut p = a;
        let mut sum = 0usize;
        while p < n decreases n - p {
            let v = out[p] as usize;
            if v == 0 { return sum; }
            sum = sum +% v;
            p = p +% v % 5 +% 1;
        }
        sum",
    ),
    (
        "records behind a local offset",
        "let base = a + 2;
        let mut i = 0usize;
        let mut sum = 0usize;
        while i < n decreases n - i {
            if out[base + i * 4 + 3] != 0 { sum = sum +% i; }
            i += 1;
        }
        sum",
    ),
];

#[test]
fn predicted_checks_do_not_add_a_loop_version() {
    for (name, body) in PREDICTED {
        let p = program(&shape(body));
        let c = implementation(&release(&p), &p, "shape").to_owned();
        assert!(checked(&c), "{name}\n{c}");
        assert_eq!(c.matches("for (;;)").count(), 1, "{name}\n{c}");
    }
}

#[test]
fn cursors_that_can_leave_the_slice_keep_every_check() {
    let edits = [
        (
            "either limit continues",
            MERGE,
            "i < x.len() && j < y.len()",
            "i < x.len() || j < y.len()",
        ),
        ("a wider step", FILTER, "k += 1", "k += 2"),
        ("two steps", FILTER, "k += 1", "k += 1; k += 1"),
        (
            "a step without a head step",
            FILTER,
            "k += 1; }\n        i += 1",
            "k += 1; } else { i += 1; }",
        ),
        (
            "a limit that moves away",
            FILTER,
            "i += 1",
            "i += 1; end += 1",
        ),
        (
            "a load before the test",
            FILTER,
            "while i < end",
            "while out[k] != 0 && i < end",
        ),
        (
            "a value that changed between two tests",
            FILTER,
            "if v >= 100 { out[k] = v; k += 1; }\n        i += 1",
            "let mut u = v; let w = y[0]; let e = u == w; u = x[0]; if e { out[k] = v; k += 1; } if u == w { i += 1; }",
        ),
        (
            "an unknown subscript on one path",
            FILTER,
            "out[k] = v",
            "let mut at = k; if v == 200 { at = v as usize; } out[at] = v",
        ),
        (
            "a call that changes the cursor",
            FILTER,
            "i += 1",
            "seen(&mut k); i += 1",
        ),
        ("a loaded cursor", FILTER, "k += 1", "k = v as usize"),
        (
            "an interval that grows",
            SEARCH,
            "hi = mid;",
            "hi = mid + 1;",
        ),
        (
            "an interval end from memory",
            SEARCH,
            "hi = mid;",
            "hi = x.len();",
        ),
        (
            "the middle of an untested interval",
            SEARCH,
            "lo + (hi - lo) / 2",
            "a + (hi - a) / 2",
        ),
        (
            "a quarter beyond the start",
            SEARCH,
            "(hi - lo) / 2",
            "(hi - lo) * 2",
        ),
        (
            "a distance below the cursor",
            SEARCH,
            "out[mid]",
            "out[mid - 1]",
        ),
        ("an inclusive limit", SEARCH, "lo < hi", "lo <= hi"),
        (
            "a nested loop",
            FILTER,
            "i += 1",
            "let mut z = 0usize; while z < 2 decreases 2 - z { z += 1; } i += 1",
        ),
    ];
    for (name, body, from, to) in edits {
        let body = body.replace("while i < x.len() decreases", "while i < end decreases");
        assert!(body.contains(from), "{name}");
        let body = format!("let mut end = x.len(); {}", body.replace(from, to));
        let p = program(&shape(&body));
        let c = implementation(&release(&p), &p, "shape").to_owned();
        assert!(checked(&c), "{name}\n{c}");
    }
    // A foreign caller could store to such a cursor through the output slice.
    let source = "pub fn shape(out: &mut [usize], k: &mut usize, n: &usize) {
            while k < n decreases n - k { out[k] = 3; k += 1; }
        }
        fn main() {}";
    let p = program(source);
    let c = implementation(&release(&p), &p, "shape").to_owned();
    assert!(checked(&c), "{c}");
}

#[test]
fn a_test_of_a_borrowed_scalar_does_not_cover_a_subscript() {
    // One path stores at the cursor, which the entry can bound. The other path stores at a
    // subscript that it tested. That test must not count if a store could change its value.
    let source = |mode: &str, k: &str, at: &str| {
        format!(
            "pub fn shape(out: &mut [usize], x: &[u32], k: {mode}) -> usize {{
                let mut i = 0usize;
                let mut j = 0usize;
                while i < x.len() decreases x.len() - i {{
                    let v = x[i];
                    let mut at = j;
                    if v == 9 {{ if {k} < out.len() {{ at = {at}; }} }}
                    out[at] = i;
                    if v > 3 {{ j += 1; }}
                    i += 1;
                }}
                j
            }}
            fn main() {{}}"
        )
    };
    for (name, source, keeps) in [
        ("a value", source("usize", "k", "k"), false),
        ("a borrowed scalar", source("&mut usize", "k", "k"), true),
        ("a sum with one", source("&usize", "k +% 1", "k +% 1"), true),
    ] {
        let p = program(&source);
        let c = implementation(&release(&p), &p, "shape").to_owned();
        assert_eq!(checked(&c), keeps, "{name}\n{c}");
    }
    // The middle of an interval that starts at a borrowed scalar.
    let halved = |mode: &str| {
        format!(
            "pub fn shape(out: &mut [usize], x: &[usize], lo: {mode}, n: usize) {{
                let mut hi = n;
                while lo < hi decreases hi - lo {{
                    let mid = lo + (hi - lo) / 2;
                    out[mid] = 3;
                    if x[0] < 7 {{ hi = mid; }} else {{ return; }}
                }}
            }}
            fn main() {{}}"
        )
    };
    for (name, mode, keeps) in [
        ("a value", "usize", false),
        ("a borrowed scalar", "&mut usize", true),
    ] {
        let p = program(&halved(mode));
        let c = implementation(&release(&p), &p, "shape").to_owned();
        assert_eq!(checked(&c), keeps, "{name}\n{c}");
    }
}

/// Slices of every relation to the limits, including ones that are too short, and offsets
/// that wrap. Every slice has one spare element for the original loop on an empty slice.
const DRIVER: &str = r#"
static uint64_t state = 88172645463325252u;
static uint64_t next(uint64_t n) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return state % n;
}
static uint32_t *fill(uint64_t len, unsigned sorted) {
    uint32_t *data = calloc(len + 1, sizeof *data), last = 0;
    for (uint64_t i = 0; i < len; i++) {
        last = sorted ? last + (uint32_t)next(20) : (uint32_t)next(220);
        data[i] = next(30) ? last : (uint32_t)(7 + 2 * next(2));
    }
    return data;
}
int main(void) {
    uint64_t hash = 1469598103934665603u;
    for (unsigned round = 0; round < 60000; round++) {
        const uint64_t lens[] = {next(90), next(40), next(40)};
        uint32_t *data[3];
        for (int i = 0; i < 3; i++) data[i] = fill(lens[i], round % 3);
        mk_slice_uint32_t out = {data[0], lens[0]}, x = {data[1], lens[1]}, y = {data[2], lens[2]};
        uint64_t a = round % 2 ? 0 : next(12), n = round % 4 ? next(lens[0] + 1) : lens[0];
        switch (round % 16) {
            case 1: n = lens[0] + next(5); break;
            case 2: a = UINT64_MAX - next(30); break;
            case 3: a = lens[0]; break;
            case 4: a = lens[0] - x.len; break;
            case 5: a = lens[0] - n; break;
        }
        uint64_t steps = n > a ? n - a : 0;
        if (steps < 4096) hash = (hash ^ SHAPE(&out, &x, &y, a, n)) * 1099511628211u;
        for (uint64_t i = 0; i < lens[0]; i++) hash = (hash ^ data[0][i]) * 1099511628211u;
        if (round % 97 == 0) printf("%u %llu\n", round, (unsigned long long)hash);
        for (int i = 0; i < 3; i++) free(data[i]);
    }
    printf("%llu\n", (unsigned long long)hash);
    return 0;
}
"#;

/// The same source with every loop guard disabled, and the number of those guards.
fn without_guards(c: &str) -> (String, usize) {
    let lines: Vec<_> = c.lines().collect();
    let mut count = 0;
    let mut text = String::new();
    for (i, line) in lines.iter().enumerate() {
        let guard = line
            .trim_start()
            .strip_prefix("if (")
            .and_then(|l| l.strip_suffix(") {"));
        match guard {
            Some(guard) if lines.get(i + 1).is_some_and(|l| l.contains("for (;;)")) => {
                count += 1;
                text.push_str(&format!("if (0 && ({guard})) {{\n"));
            }
            _ => text.push_str(&format!("{line}\n")),
        }
    }
    (text, count)
}

#[test]
fn guarded_loops_match_the_original_loop_inside_and_outside_the_slices() {
    for (name, body) in POSITIVE {
        let p = program(&shape(body));
        let c = release(&p);
        let (original, guards) = without_guards(&c);
        assert!(guards > 0, "{name}");
        let driver = DRIVER.replace("SHAPE", &format!("mk_fn{}", function(&p, "shape").0));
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
}
