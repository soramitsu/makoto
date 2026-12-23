//! Early exits of loops that a release specializes, in functions that own heap values.
use super::*;

fn program(source: &str) -> Program {
    makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2,
        &[("src/main.mkt", source.as_bytes())],
        &makoto_front::Options {
            package: "exits".into(),
            granted: None,
        },
        &[],
    )
    .unwrap_or_else(|diagnostics| panic!("{diagnostics:?}\n{source}"))
    .program
}

/// Count the live allocations of the unit in `mk_live_blocks`. A library has the C heap.
fn count_allocations(source: &str) -> String {
    let (head, body) = source
        .split_once("\n#include <string.h>\n")
        .expect("the emitter's header");
    let counted = r#"
static long mk_live_blocks;
static inline __attribute__((unused)) void *counted_calloc(size_t count, size_t size) {
    void *p = calloc(count, size);
    mk_live_blocks += p != 0;
    return p;
}
static inline __attribute__((unused)) void *counted_malloc(size_t size) {
    void *p = malloc(size);
    mk_live_blocks += p != 0;
    return p;
}
static inline __attribute__((unused)) void *counted_realloc(void *old, size_t size) {
    void *p = realloc(old, size);
    mk_live_blocks += !old && p;
    return p;
}
static inline __attribute__((unused)) void counted_free(void *p) {
    mk_live_blocks -= p != 0;
    free(p);
}
#define calloc counted_calloc
#define malloc counted_malloc
#define realloc counted_realloc
#define free counted_free
"#;
    format!("{head}\n#include <string.h>\n{counted}{body}")
}

/// Values that a function can own across a loop: their setup, and a use after the loop.
const OWNERS: [(&str, &str, &str); 10] = [
    ("nothing", "", ""),
    (
        "integer",
        "let big = make(x);",
        "if big == 3 { return 1000; }",
    ),
    (
        "unsigned",
        "let mut big = make(x) as BigUint; big = big + 1;",
        "if big == 3BigUint { return 1000; }",
    ),
    (
        "record",
        "let pair = Pair { a: make(x), b: make(x + 1) };",
        "if pair.a == pair.b { return 1000; }",
    ),
    (
        "tuple",
        "let pair = (make(x), 3u8);",
        "if pair.0 == 3 { return 1000; }",
    ),
    (
        "option",
        "let held = if x == 0 { None } else { Some(make(x)) };",
        "match held { Some(big) => { if big == 3 { return 1000; } } None => {} }",
    ),
    (
        "table",
        "let held = [make(x), make(x + 1), 5];",
        "if held[0] == held[1] { return 1000; }",
    ),
    (
        "integers in a vector",
        "let mut held: Vec<BigInt> = vec_new();
        let room = vec_try_reserve(&mut held, 1);
        if !room { return 2000; }
        vec_push(&mut held, make(x));",
        "if held.len() == 3 { return 1000; }",
    ),
    (
        "words in a vector",
        "let mut held: Vec<u32> = vec_new();
        let room = vec_try_reserve(&mut held, 9);
        if !room { return 2000; }
        vec_push(&mut held, 5);",
        "if held.len() == 3 { return 1000; }",
    ),
    (
        "a box",
        "match box_try_new(make(x)) { None => { return 2000; } Some(held) => {",
        "let big = *held; if big == 3 { return 1000; } } }",
    ),
];

/// Loops whose release lowering leaves the function early, with text that shows it.
const EXITS: [(&str, &str, &str); 13] = [
    (
        "equal words",
        "if (different)",
        "if w.len() != z.len() { return 9; }
        while i < w.len() decreases w.len() - i { if w[i] != z[i] { return 3; } i += 1; }",
    ),
    (
        "equal bytes",
        "",
        "if a.len() != b.len() { return 9; }
        while i < a.len() decreases a.len() - i { if a[i] != b[i] { return 3; } i += 1; }",
    ),
    (
        "first different word",
        "if (different) break;",
        "if w.len() != z.len() { return 9; }
        while i < w.len() decreases w.len() - i { if w[i] != z[i] { return i; } i += 1; }",
    ),
    (
        "first different byte",
        "",
        "while i < a.len() && i < b.len() decreases a.len() - i { if a[i] != b[i] { return i; } i += 1; }",
    ),
    (
        "order",
        "",
        "while i < a.len() && i < b.len() decreases a.len() - i {
            if a[i] < b[i] { return 3; }
            if a[i] > b[i] { return 5; }
            i += 1;
        }",
    ),
    (
        "order of two ranges",
        "",
        "let half = a.len() / 2;
        while i < half decreases half - i {
            if a[i] < a[half + i] { return 3; }
            if a[i] > a[half + i] { return 5; }
            i += 1;
        }",
    ),
    (
        "first difference through a break",
        "",
        "let mut at = 0usize;
        while i < a.len() && i < b.len() decreases a.len() - i {
            if a[i] != b[i] { at = i + 1; break; }
            i += 1;
        }
        if at > 0 { return at + 100; }",
    ),
    (
        "binary search",
        "",
        "let mut hi = n;
        while i < hi decreases hi - i {
            let mid = i + (hi - i) / 2;
            if w[mid] == key { return mid; }
            if w[mid] < key { i = mid + 1; } else { hi = mid; }
        }",
    ),
    (
        "delimiter",
        "delimiter",
        "while i < a.len() decreases a.len() - i { if a[i] == 7 { return i; } i += 1; }",
    ),
    (
        "end of a run",
        "words[j] ^= delimiter",
        "while i < a.len() decreases a.len() - i { if a[i] != 100 { return i; } i += 1; }",
    ),
    (
        "first large word",
        "word_hit",
        "while i < w.len() decreases w.len() - i { if w[i] > 4000000000 { return i; } i += 1; }",
    ),
    (
        "count",
        "matches",
        "let mut found = 0usize;
        while i < a.len() decreases a.len() - i { if a[i] == 7 { found += 1; } i += 1; }
        if found == 1 { return 4; }",
    ),
    (
        "sum",
        "partial_sum",
        "let mut total = 0u64;
        while i < a.len() decreases a.len() - i { total += a[i] as u64; i += 1; }
        if total % 2 == 1 { return 4; }",
    ),
];

const LOOP_PARAMS: &str = "a: &[u8], b: &[u8], w: &[u32], z: &[u32], n: usize, key: u32";

/// One exported function for each owner and exit, in that order.
fn early_exits() -> String {
    let mut source = "
        #[derive(Copy)]
        struct Pair { a: BigInt, b: BigInt }
        fn make(x: u64) -> BigInt { (x as BigInt) * 340282366920938463463374607431768211457BigInt }
        fn main() {}
    "
    .to_owned();
    for (exit, (_, _, body)) in EXITS.iter().enumerate() {
        for (owner, (_, setup, used)) in OWNERS.iter().enumerate() {
            source += &format!(
                "pub fn run_{exit}_{owner}({LOOP_PARAMS}, x: u64) -> usize uses alloc {{
                    let mut i = 0usize; {setup} {body} {used} i + 200
                }}\n"
            );
        }
        // An exclusive loan makes the callee keep a count of its own for `big`.
        source += &format!(
            "fn inner_{exit}({LOOP_PARAMS}, big: BigInt, out: &mut usize) -> usize {{
                let mut i = 0usize; out = n; {body} if big == 3 {{ return 1000; }} i + 200
            }}
            pub fn run_{exit}_{}({LOOP_PARAMS}, x: u64) -> usize uses alloc {{
                let mut out = 0usize;
                inner_{exit}(&a, &b, &w, &z, n, key, make(x), &mut out)
            }}\n",
            OWNERS.len()
        );
    }
    source
}

/// Every pair of lengths up to 70 and position of the difference. Nothing stays allocated
/// after a call, and the result does not depend on what the function owns.
const EXIT_DRIVER: &str = r#"
#include <stdio.h>
typedef uint64_t (*mk_case)(mk_slice_uint8_t *, mk_slice_uint8_t *, mk_slice_uint32_t *, mk_slice_uint32_t *, uint64_t, uint32_t, uint64_t);
int main(void) {
    static const mk_case cases[EXITS][OWNERS] = { CASES };
    static uint8_t a[70], b[70];
    static uint32_t w[70], z[70];
    uint64_t results = 0;
    for (uint64_t len = 0; len <= 70; ++len) for (uint64_t at = 0; at <= len; ++at) for (int up = 0; up < 2; ++up) {
        for (uint64_t i = 0; i < len; ++i) { a[i] = b[i] = 100; w[i] = z[i] = (uint32_t)(3 * i); }
        if (at < len) { a[at] = up ? 200 : 7; w[at] = up ? UINT32_C(4000000001) : (uint32_t)(3 * at + 1); }
        for (int beyond = 0; beyond < 2; ++beyond) {
            /* An end past the slice leaves the loop for its fallback. The first probe hits. */
            if (beyond && len < 2) continue;
            const uint64_t n = len + (uint64_t)beyond;
            const uint32_t key = beyond ? w[n / 2] : w[at < len ? at : 0] + (uint32_t)(at == len);
            for (int e = 0; e < EXITS; ++e) {
                uint64_t expected = 0;
                for (int o = 0; o < OWNERS; ++o) {
                    const long before = mk_live_blocks;
                    const uint64_t result = cases[e][o](
                        &(mk_slice_uint8_t){a, len}, &(mk_slice_uint8_t){b, len},
                        &(mk_slice_uint32_t){w, len}, &(mk_slice_uint32_t){z, len}, n, key, len + 1);
                    if (!o) expected = result;
                    if (result != expected || mk_live_blocks != before) {
                        printf("exit %d, owner %d, length %d, difference %d: result %d, expected %d, %ld blocks kept\n",
                            e, o, (int)len, (int)at, (int)result, (int)expected, mk_live_blocks - before);
                        return 1;
                    }
                }
                results = results * UINT64_C(1099511628211) + expected;
            }
        }
    }
    printf("%llu\n", (unsigned long long)results);
    return 0;
}
"#;

/// The specialized loops leave a function from code that has no Core `Return` of its own.
/// No such exit may skip the release of a big integer, a box or a vector.
#[test]
fn early_exits_of_specialized_loops_release_every_owned_value() {
    let p = program(&early_exits());
    makoto_validate::validate(&p).unwrap();
    let modules = ["main".to_owned()].into_iter().collect();
    let owners = OWNERS.len() + 1;
    let id = |name: String| p.fns.iter().position(|f| f.name.name == name).unwrap();
    let cases: Vec<_> = (0..EXITS.len())
        .map(|e| {
            let row: Vec<_> = (0..owners)
                .map(|o| format!("mk_fn{}", id(format!("run_{e}_{o}"))))
                .collect();
            format!("{{{}}}", row.join(", "))
        })
        .collect();
    let driver = EXIT_DRIVER.replace("CASES", &cases.join(", "));
    let driver = driver
        .replace("EXITS", &EXITS.len().to_string())
        .replace("OWNERS", &owners.to_string());

    let mut results = Vec::new();
    for (mode, library) in [
        (Mode::Checked, false),
        (Mode::Checked, true),
        (Mode::Release, false),
        (Mode::Release, true),
    ] {
        let mut c = if library {
            emit_library(&p, mode, &modules, false)
        } else {
            emit_c(&p, mode)
        }
        .unwrap();
        if !library {
            // The driver has its own entry.
            c = c.replace("int main(void) {", "int unit_entry(void) {");
        }
        if mode == Mode::Release {
            for (name, marker, _) in EXITS {
                assert!(
                    marker.is_empty() || c.matches(marker).count() >= owners,
                    "{name}, library: {library}"
                );
            }
            // Only a library skips a common prefix.
            assert_eq!(c.matches("mk_shared_bytes(").count() >= 4 * owners, library);
        }
        let c = count_allocations(&c) + &driver;
        for sanitize in [false, true] {
            let out = native::compile_and_run(&c, sanitize);
            let text = String::from_utf8_lossy(&out.stdout).into_owned();
            let errors = String::from_utf8_lossy(&out.stderr);
            assert!(
                out.status.success() && errors.is_empty(),
                "{mode:?}, library: {library}\n{text}{errors}"
            );
            results.push(text);
        }
    }
    assert!(results.iter().all(|r| *r == results[0]), "{results:?}");
}
