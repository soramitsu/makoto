//! Pass surface-level arbitrary-precision operations through both C generation modes.
use super::*;

fn program(source: &str) -> Program {
    makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2,
        &[("src/main.mkt", source.as_bytes())],
        &makoto_front::Options {
            package: "big".into(),
            granted: None,
        },
        &[],
    )
    .unwrap_or_else(|e| {
        let show = |d: &makoto_base::Diagnostic| format!("{}: {}", d.message, &source[d.span.lo as usize..d.span.hi as usize]);
        panic!("{}", e.iter().map(show).collect::<Vec<_>>().join("\n"))
    })
    .program
}

#[test]
fn signed_magnitudes_round_trip_without_a_machine_word_ceiling() {
    let p = program(
        r#"
        fn main() uses io {
            let hi: BigUint = 340282366920938463463374607431768211457;
            let product = hi * hi;
            let a = -(product as BigInt) - 3;
            print_bigint(a / (hi as BigInt));
            println();
            print_bigint(a % (hi as BigInt));
            println();
            print_biguint(product);
            println();
            let small = (product / hi) - 2;
            print_bool((small as u128) == u128::MAX);
            print_bool((i128::MIN as BigInt) == -170141183460469231731687303715884105728BigInt);
            print_bool(((i128::MIN as BigInt) as i128) == i128::MIN);
            print_bool((u128::MAX as BigUint) == small);
            print_bool(hi > small);
            print_bool([hi, hi] == [product / hi, small + 2]);
            print_bool(((-1i8) as BigInt) < 0);
        }
    "#,
    );
    let x = (num_bigint::BigInt::from(1u8) << 128usize) + 1u8;
    let expected = format!("-{x}\n-3\n{}\n{}", &x * &x, "true".repeat(7));
    expect_normal(p, 0, expected.as_bytes());
}

#[test]
fn invalid_unsigned_results_and_division_fault_in_checked_code() {
    for (expr, code) in [
        ("0BigUint - 1BigUint", 102),
        ("(-1BigInt) as BigUint", 102),
        (
            "340282366920938463463374607431768211456BigUint as u128",
            102,
        ),
        ("1BigInt / 0BigInt", 103),
        ("1BigUint % 0BigUint", 103),
    ] {
        let p = program(&format!("fn main() {{ let x = {expr}; }}"));
        let out = run(&p, Mode::Checked, false);
        assert_eq!(out.status.code(), Some(code), "{expr}");
    }
}

/// Count the unit's allocations and report at the entry's return whether any survive.
fn counting(source: &str) -> String {
    let (head, body) = source.split_once("\n#include <string.h>\n").expect("the emitter's header");
    let counted = r#"
static long mk_live_blocks;
static inline void *counted_calloc(size_t n, size_t size) {
    void *p = calloc(n, size);
    mk_live_blocks += p != 0;
    return p;
}
static inline void counted_free(void *p) {
    mk_live_blocks -= p != 0;
    free(p);
}
#define calloc counted_calloc
#define free counted_free
"#;
    let (body, main) = body.rsplit_once("int main(void) {").expect("a process entry");
    let main = main.replace("return 0;", "return mk_live_blocks != 0;");
    format!("{head}\n#include <string.h>\n{counted}{body}int main(void) {{{main}")
}

/// Run in both modes, optimized and under AddressSanitizer and UBSan, and require that every
/// allocation is released exactly once.
fn expect_released(source: &str, stdout: &str) {
    let p = program(source);
    makoto_validate::validate(&p).unwrap();
    for mode in [Mode::Checked, Mode::Release] {
        let c = counting(&emit_c(&p, mode).unwrap());
        for sanitize in [false, true] {
            let out = native::compile_and_run(&c, sanitize);
            assert!(out.stderr.is_empty(), "{}", String::from_utf8_lossy(&out.stderr));
            assert_eq!(String::from_utf8_lossy(&out.stdout), stdout, "{mode:?} {sanitize}");
            assert_eq!(out.status.code(), Some(0), "live allocations at exit, {mode:?}");
        }
    }
}

#[test]
fn values_in_plain_storage_are_released_once() {
    let source = r#"
        #[derive(Copy)]
        struct Pair { a: BigInt, b: BigInt }
        struct Named { pair: Pair, tag: u8, list: [BigUint; 2] }
        enum Shape { Empty, One(BigInt), Two(BigInt, u8, Pair) }

        fn big(n: BigInt) -> BigInt { n * 1606938044258990275541962092341162602522202993782792835301376 + n }
        fn same(x: BigInt) -> BigInt { x }
        fn constant() -> BigInt { -1606938044258990275541962092341162602522202993782792835301376 }
        fn swap(p: Pair) -> Pair { Pair { a: p.b, b: p.a } }
        fn reassign(x: BigInt, n: u32) -> BigInt {
            let mut y = x;
            for i in 0..n { y = y + x; }
            y
        }
        fn bump(x: &mut Pair, step: BigInt) { x.a = x.a + step; x.a += step; x.b = x.a; }
        fn first(xs: &[BigInt], flag: bool) -> BigInt {
            if flag { return xs[0]; }
            xs[xs.len() - 1]
        }
        fn pick(s: Shape) -> BigInt {
            match s {
                Shape::Empty => 7,
                Shape::One(x) => x,
                Shape::Two(x, k, p) => x + (k as BigInt) + p.b,
            }
        }
        fn find(x: BigInt) -> Option<BigInt> { if x < 0 { None } else { Some(x + 1) } }
        fn power(x: BigInt, n: u32) -> BigInt decreases n { if n == 0 { 1 } else { x * power(x, n - 1) } }

        fn main() uses io {
            let a = big(3);
            let b = big(-5);
            let mut p = Pair { a: a, b: b };
            p = swap(p);
            p.a = p.a + p.b;
            p.a = p.a;
            let q = p;
            print_bool(q == p && same(a) == a && p.b == a);
            let mut n = Named { pair: q, tag: 1, list: [a as BigUint; 2] };
            n.list[1] = n.list[0] + 1;
            n.pair = swap(n.pair);
            let m = n;
            print_bool(m.pair.a == a && m.list[1] - m.list[0] == 1);
            let mut moving = Pair { a: a, b: b };
            bump(&mut moving, a);
            let x = moving.b;
            bump(&mut moving, x);
            print_bool(x == a * 3 && moving.b == a * 9);
            let xs = [a, b, x];
            print_bool(first(&xs, true) == a && first(&xs, false) == x);
            print_bool(pick(Shape::Empty) == 7 && pick(Shape::One(a)) == a);
            print_bool(pick(Shape::Two(a, 2, p)) == a * 2 + 2);
            match find(a) { Some(y) => print_bool(y == a + 1), None => print_bool(false) }
            match find(b) { Some(y) => print_bool(false), None => print_bool(true) }
            print_bool(reassign(a, 9) == a * 10);
            print_bool(power(a, 6) / power(a, 5) == a && power(a, 6) % a == 0);
            print_bool(constant() > b && -constant() < a);
            let mut total: BigInt = 0;
            let mut k: u32 = 0;
            while k < 400 decreases 400 - k {
                let square = (k as BigInt) * a;
                if k % 7 == 0 { k += 1; continue; }
                if k == 395 { break; }
                total += square * square;
                k += 1;
            }
            print_bigint(total % 1000000007);
            println();
        }
    "#;
    // The loop's sum of squares over the visited k, times a squared.
    let a = (num_bigint::BigInt::from(3) << 200) + 3;
    let sum: u64 = (0..395u64).filter(|k| k % 7 != 0).map(|k| k * k).sum();
    let total = (&a * &a * sum) % 1000000007;
    expect_released(source, &format!("{}{total}\n", "true".repeat(11)));
}

#[test]
fn values_in_heap_storage_are_released_once() {
    let source = r#"
        #[derive(Copy)]
        struct Item { key: BigUint, weight: u8 }
        struct Bag { items: Vec<Item>, total: BigInt }
        struct Node { value: BigInt, rest: Option<Box<Node>> }

        fn big(n: BigInt) -> BigInt { n * 1606938044258990275541962092341162602522202993782792835301376 + n }
        fn fill(v: &mut Vec<BigInt>, n: u64) -> bool uses alloc {
            for i in 0..n {
                let room = vec_try_reserve(&mut v, 1);
                if !room { return false; }
                vec_push(&mut v, big(i as BigInt));
            }
            true
        }
        fn sum(b: &Bag) -> BigInt {
            let mut t = b.total;
            for i in 0..b.items.len() { t += b.items[i].key as BigInt; }
            t
        }
        fn close(b: Bag) -> BigInt { b.total }
        fn chain(n: u32) -> Option<Box<Node>> uses alloc decreases n {
            if n == 0 { None } else { box_try_new(Node { value: big(n as BigInt), rest: chain(n - 1) }) }
        }
        fn main() -> u8 uses io, alloc {
            let mut v: Vec<BigInt> = vec_new();
            let filled = fill(&mut v, 12);
            if !filled { return 1; }
            let last = vec_pop(&mut v);
            vec_pop(&mut v);
            print_bool(last == Some(big(11)));
            let gone = vec_remove(&mut v, 2);
            vec_remove(&mut v, 0);
            let swapped = vec_swap_remove(&mut v, 0);
            print_bool(gone == big(2) && swapped == big(1) && v[0] == big(9));
            vec_insert(&mut v, 1, gone);
            let prior = mem_replace(&mut v[0], swapped);
            mem_replace(&mut v[1], prior);
            print_bool(prior == big(9) && v[1] == prior && v[0] == big(1));
            v[2] = v[1] + v[0];
            let mut w: Vec<BigInt> = vec_new();
            let room = vec_try_reserve(&mut w, 8);
            if !room { return 1; }
            vec_extend_from_slice(&mut w, &v[1..4]);
            vec_truncate(&mut v, 1);
            print_bool(w[0] == big(9) && w[1] == big(10) && v.len() == 1);
            mem_swap(&mut v, &mut w);
            print_bool(v.len() == 3 && w[0] == big(1));
            w = v;
            print_bool(w.len() == 3);

            let mut items: Vec<Item> = vec_new();
            let room = vec_try_reserve(&mut items, 2);
            if !room { return 1; }
            vec_push(&mut items, Item { key: big(4) as BigUint, weight: 1 });
            let it = Item { key: big(5) as BigUint, weight: 2 };
            vec_push(&mut items, it);
            let mut bag = Bag { items: items, total: big(1) };
            bag.total = bag.total + it.weight as BigInt;
            print_bool(sum(&bag) == big(10) + 2);
            print_bool(close(bag) == big(1) + 2);

            match box_try_new(big(6)) {
                Some(b) => { let inner = *b; print_bool(inner == big(6)); }
                None => { return 1; }
            }
            match shared_try_new(big(8)) {
                Some(s) => { let t = shared_clone(&s); print_bool(*t == *s && *t == big(8)); }
                None => { return 1; }
            }
            let list = chain(5);
            match list {
                Some(node) => { let head = *node; print_bool(head.value == big(5)); },
                None => { return 1; }
            }
            println();
            0
        }
    "#;
    expect_released(source, &format!("{}\n", "true".repeat(11)));
}

const COMPARISONS: &str = r#"
        pub fn minus(a: &[u8], b: &[u8], n: usize, k: usize) -> usize {
            let mut i = 0usize;
            while i < a.len() && i < b.len() && (i as BigInt) < (n as BigInt) - (k as BigInt) decreases a.len() - i {
                if a[i] != b[i] { return i; }
                i += 1;
            }
            i
        }
        pub fn plus(a: &[u8], b: &[u8], n: usize, k: usize) -> usize {
            let mut i = 0usize;
            while i < a.len() && i < b.len() && (i as BigUint) + (k as BigUint) < (n as BigUint) decreases a.len() - i {
                if a[i] != b[i] { return i; }
                i += 1;
            }
            i
        }
        pub fn same(a: &[u32], b: &[u32], seed: BigUint) -> bool {
            let owned = seed * seed;
            if a.len() != b.len() { return false; }
            let mut i = 0usize;
            while i < a.len() decreases a.len() - i {
                if a[i] != b[i] { return false; }
                i += 1;
            }
            owned > seed
        }
        pub fn first(a: &[u8], b: &[u8], seed: BigInt) -> usize {
            let owned = seed * seed;
            let mut i = 0usize;
            while i < a.len() && i < b.len() decreases a.len() - i {
                if a[i] != b[i] { return i; }
                i += 1;
            }
            if owned > seed { i } else { 0 }
        }
"#;

/// Loops that compare slices invite faster code. It must compute limits in
/// exact integers, wherever the slices differ, and leave through the release.
#[test]
fn comparison_loops_use_exact_limits_and_release_on_every_exit() {
    let main = r#"
        fn main() uses io {
            let bytes = [7u8; 64];
            let words = [7u32; 64];
            let max = usize::MAX;
            print_bool(minus(&bytes, &bytes, 3, 5) == 0);
            print_bool(minus(&bytes, &bytes, 5, 3) == 2);
            print_bool(minus(&bytes, &bytes, max, 0) == 64);
            print_bool(plus(&bytes, &bytes, 3, 5) == 0);
            print_bool(plus(&bytes, &bytes, max, max) == 0);
            print_bool(plus(&bytes, &bytes, max, max - 40) == 40);
            let hi: BigUint = 340282366920938463463374607431768211457;
            print_bool(same(&words, &words, hi));
            print_bool(first(&bytes, &bytes, hi as BigInt) == 64);
            let mut right = true;
            let mut k = 0usize;
            while k < 64 decreases 64 - k {
                let mut b = bytes;
                let mut w = words;
                b[k] = 9;
                w[k] = 9;
                right = right && !same(&words, &w, hi) && first(&bytes, &b, hi as BigInt) == k;
                right = right && minus(&bytes, &b, 64, 0) == k && plus(&bytes, &b, 64, 0) == k;
                k += 1;
            }
            print_bool(right);
        }
    "#;
    expect_released(&format!("{COMPARISONS}{main}"), &"true".repeat(9));
}

#[derive(Debug)]
enum DriverBuild {
    Optimized,
    Sanitized,
    #[cfg(not(windows))]
    ThreadSanitized,
}

fn run_library_driver(dir: &Directory, mode: Mode, build: DriverBuild, flags: &[&str]) {
    #[cfg(windows)]
    let (mut cc, executable) = (super::native::windows_clang::command(), "driver.exe");
    #[cfg(not(windows))]
    let (mut cc, executable) = (Command::new("/usr/bin/clang"), "driver");
    cc.current_dir(&dir.0)
        .args(["-std=c11", "-Wall", "-Wextra", "-g"])
        .args(flags);
    match build {
        DriverBuild::Optimized => {
            cc.arg("-O2");
        }
        DriverBuild::Sanitized => {
            #[cfg(windows)]
            super::native::windows_clang::sanitize(&mut cc);
            #[cfg(not(windows))]
            cc.arg("-fsanitize=address,undefined");
        }
        #[cfg(not(windows))]
        DriverBuild::ThreadSanitized => {
            cc.arg("-fsanitize=thread");
        }
    }
    let out = cc
        .args(["big.c", "driver.c", "-o", executable])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{mode:?} {build:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = Command::new(dir.0.join(executable)).output().unwrap();
    assert!(
        out.status.success() && out.stderr.is_empty(),
        "{mode:?} {build:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Libraries in release mode use loop code that programs do not.
#[test]
fn library_comparison_loops_use_exact_limits_and_release_on_every_exit() {
    let p = program(&format!("{COMPARISONS}fn main() {{}}"));
    let modules = ["main".to_owned()].into_iter().collect();
    let driver = r#"
#include "big.h"
#include <assert.h>
#include <stdlib.h>
#undef calloc
#undef free
void *calloc(size_t, size_t);
void free(void *);
static long live;
void *counted_calloc(size_t n, size_t size) { ++live; return calloc(n, size); }
void counted_free(void *p) { live -= p != 0; free(p); }
#define N(x) makoto_3big_##x
#define F(x) makoto_3big_4main_##x
int main(void) {
    uint8_t a[70], b[70];
    uint32_t v[70], w[70];
    const uint64_t limbs[3] = {5, 0, 7};
    N(big) seed = N(big_import)(limbs, 3, 0);
    const long before = live;
    for (size_t n = 0; n <= 70; ++n) {
        for (size_t k = 0; k <= n; ++k) {
            for (size_t i = 0; i < 70; ++i) { a[i] = b[i] = 7; v[i] = w[i] = 7; }
            if (k < n) { b[k] = 9; w[k] = 9; }
            N(slice_uint8_t) s = {a, n}, t = {b, n};
            N(slice_uint32_t) x = {v, n}, y = {w, n};
            assert(F(same)(&x, &y, seed) == (k == n));
            assert(F(first)(&s, &t, seed) == k);
            for (size_t cut = 0; cut <= n; cut += 5) {
                const size_t limit = n - cut < k ? n - cut : k;
                assert(F(minus)(&s, &t, n, cut) == limit && F(plus)(&s, &t, n, cut) == limit);
            }
            // Both limits lie below zero, where 64-bit arithmetic wraps around.
            assert(F(minus)(&s, &t, 3, 5) == 0 && F(minus)(&s, &t, 0, SIZE_MAX) == 0);
            assert(F(plus)(&s, &t, 3, 5) == 0 && F(plus)(&s, &t, 1, SIZE_MAX) == 0);
            assert(live == before);
        }
    }
    N(big_discard)(seed);
    assert(live == 0);
    return 0;
}
"#;
    for mode in [Mode::Checked, Mode::Release] {
        let (unit, header) = makoto_cgen::emit_library_pair(&p, mode, &modules).unwrap();
        for build in [DriverBuild::Optimized, DriverBuild::Sanitized] {
            let dir = Directory::new();
            fs::write(dir.0.join("big.c"), &unit).unwrap();
            fs::write(dir.0.join("big.h"), &header).unwrap();
            fs::write(dir.0.join("driver.c"), driver).unwrap();
            let counted = ["-Dcalloc=counted_calloc", "-Dfree=counted_free"];
            run_library_driver(&dir, mode, build, &counted);
        }
    }
}

#[test]
fn patterns_ranges_and_constant_tables_use_exact_values() {
    let source = r#"
        #[derive(Copy)]
        struct Row { key: BigInt, value: Option<BigUint> }
        const EDGE: BigInt = 1 << 200;
        const TABLE: [BigInt; 4] = [EDGE, -EDGE, 0, EDGE + 1];
        const ROWS: [Row; 2] = [Row { key: EDGE, value: Some(3 << 90) }, Row { key: 5, value: None }];
        const SQUARE: Row = Row { key: EDGE * EDGE, value: None };

        fn kind(n: BigInt) -> u8 {
            match n {
                0 => 1,
                1606938044258990275541962092341162602522202993782792835301376 => 2,
                -1606938044258990275541962092341162602522202993782792835301376 => 3,
                _ => 4,
            }
        }
        fn band(n: Option<BigUint>) -> u8 {
            match n {
                Some(0..=9) => 1,
                Some(10 | 1606938044258990275541962092341162602522202993782792835301376) => 2,
                Some(n) => if n > 11 { 3 } else { 4 },
                None => 5,
            }
        }
        fn sum(xs: &[BigInt]) -> BigInt {
            let mut total: BigInt = 0;
            for i in 0..xs.len() { total += xs[i]; }
            total
        }
        fn look(rows: &[Row], key: BigInt) -> Option<BigUint> {
            for i in 0..rows.len() { if rows[i].key == key { return rows[i].value; } }
            None
        }
        fn main() uses io {
            print_bool(kind(0) == 1 && kind(EDGE) == 2 && kind(-EDGE) == 3 && kind(EDGE - 1) == 4);
            print_bool(band(Some(9)) == 1 && band(Some(10)) == 2 && band(Some(EDGE as BigUint)) == 2);
            print_bool(band(Some(EDGE as BigUint + 1)) == 3 && band(Some(11)) == 4 && band(None) == 5);
            let mut copy = TABLE;
            let rows = ROWS;
            print_bool(sum(&copy) == EDGE + 1 && TABLE[3] == EDGE + 1);
            print_bool(look(&rows, EDGE) == Some(3 << 90) && look(&rows, 5) == None && look(&rows, 6) == None);
            print_bool(SQUARE.key >> 200 == EDGE && ROWS[1].key == 5);
            copy[2] = copy[0] * copy[1];
            print_bool(copy[2] == -SQUARE.key && TABLE[2] == 0 && copy != TABLE);
            let mut total: BigInt = 0;
            for i in EDGE..EDGE + 3 { total += i - EDGE; }
            for i in -EDGE - 2..=-EDGE { if i == -EDGE - 1 { continue; } total += i + EDGE; }
            for i in EDGE..0 { total += i; }
            print_bool(total == 1);
        }
    "#;
    expect_released(source, &"true".repeat(8));
}

#[test]
fn bitwise_operations_and_shifts_use_infinite_twos_complement() {
    use num_bigint::BigInt;
    let power = |k: u32| BigInt::from(1) << k;
    let values: Vec<BigInt> = [0i64, 1, -1, 6, -7, i64::MAX, i64::MIN]
        .map(BigInt::from)
        .into_iter()
        .chain([power(63), power(64) - 1, -power(64), power(200) + 12345, -power(200) + 1, -power(128)])
        .collect();
    let counts = [0u32, 1, 62, 63, 64, 65, 127, 200, 1000];
    let mut expected = String::new();
    let mut show = |value: BigInt| expected.push_str(&format!("{value}\n"));
    for a in &values {
        show(!a);
        for b in &values {
            show(a & b);
            show(a | b);
            show(a ^ b);
        }
        for k in counts {
            show(a << k);
            show(a >> k);
        }
        show((((a << 7u32) & &values[3]) | &values[4]) ^ &values[8]);
    }
    let list = |xs: Vec<String>| xs.join(", ");
    let source = format!(
        "fn show(x: BigInt) uses io {{ print_bigint(x); println(); }}
        fn compound(x: BigInt, k: u32) -> BigInt {{
            let mut y = x; y <<= k; y &= 6; y |= -7; y ^= 18446744073709551615; y
        }}
        fn main() uses io {{
            let v = [{}];
            let counts = [{}];
            for i in 0..v.len() {{
                show(!v[i]);
                for j in 0..v.len() {{ show(v[i] & v[j]); show(v[i] | v[j]); show(v[i] ^ v[j]); }}
                for j in 0..counts.len() {{ show(v[i] << counts[j]); show(v[i] >> counts[j]); }}
                show(compound(v[i], 7));
            }}
        }}",
        list(values.iter().map(|v| format!("{v}BigInt")).collect()),
        list(counts.iter().map(|k| format!("{k}u32")).collect()),
    );
    expect_released(&source, &expected);
}

/// A native library accepts and returns big integers under the documented ownership rules,
/// including from several threads.
#[test]
fn libraries_exchange_owned_integers() {
    let source = r#"
        #[derive(Copy)]
        pub struct Fraction { num: BigInt, den: BigUint }
        pub fn half(x: Fraction) -> Fraction { Fraction { num: x.num, den: x.den * 2 } }
        pub fn scale(x: &mut Fraction, k: BigInt) { x.num = x.num * k; }
        pub fn total(xs: &[BigInt]) -> BigInt {
            let mut t: BigInt = 0;
            for i in 0..xs.len() { t += xs[i]; }
            t
        }
        pub fn first(xs: &[BigInt; 3]) -> BigInt { xs[0] }
        fn main() {}
    "#;
    let p = program(source);
    let modules = ["main".to_owned()].into_iter().collect();
    let driver = r#"
#include <assert.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <process.h>
#undef small
#else
#include <pthread.h>
#endif
#define N(x) makoto_3big_##x
#define F(x) makoto_3big_4main_##x
static N(big) shared;
#ifdef _WIN32
static unsigned __stdcall work(void *arg) {
#else
static void *work(void *arg) {
#endif
    (void)arg;
    for (int i = 0; i < 2000; ++i) {
        N(big) three[3] = {N(big_share)(shared), {.small = i}, {.small = -i}};
        N(slice_mk_big) xs = {three, 3};
        N(big) sum = F(total)(&xs);
        uint64_t limb[3];
        assert(N(big_export)(sum, limb, 3) == 3 && limb[0] == 5 && limb[1] == 0 && limb[2] == 7 && sum.small < 0);
        N(big_discard)(sum);
        N(big_discard)(three[0]);
    }
    return 0;
}
int main(void) {
    const uint64_t limbs[4] = {5, 0, 7, 0};
    shared = N(big_import)(limbs, 4, 1);
    N(s0) f = {N(big_share)(shared), N(big_import)(limbs, 3, 0)}, g = F(half)(f);
    uint64_t low = 0;
    assert(N(big_export)(g.f1, &low, 1) == 3 && low == 10);
    F(scale)(&f, (N(big)){.small = -1});
    assert(f.f0.small == 1 && N(big_export)(f.f0, 0, 0) == 3);
    N(big) minimum = N(big_import)((const uint64_t[1]){UINT64_C(1) << 63}, 1, 1);
    assert(!minimum.p && minimum.small == INT64_MIN);
    N(big_discard)(f.f0); N(big_discard)(f.f1); N(big_discard)(g.f0); N(big_discard)(g.f1);
#ifdef _WIN32
    HANDLE t[4];
    for (int i = 0; i < 4; ++i) {
        t[i] = (HANDLE)_beginthreadex(NULL, 0, work, NULL, 0, NULL);
        assert(t[i] != NULL);
    }
    for (int i = 0; i < 4; ++i) {
        assert(WaitForSingleObject(t[i], INFINITE) == WAIT_OBJECT_0);
        assert(CloseHandle(t[i]));
    }
#else
    pthread_t t[4];
    for (int i = 0; i < 4; ++i) assert(!pthread_create(&t[i], 0, work, 0));
    for (int i = 0; i < 4; ++i) assert(!pthread_join(t[i], 0));
#endif
    N(big_discard)(shared);
    return 0;
}
"#;
    for mode in [Mode::Checked, Mode::Release] {
        let (unit, header) = makoto_cgen::emit_library_pair(&p, mode, &modules).unwrap();
        assert!(!header.contains(" mk_"), "{header}");
        for build in [
            DriverBuild::Optimized,
            DriverBuild::Sanitized,
            #[cfg(not(windows))]
            DriverBuild::ThreadSanitized,
        ] {
            let dir = Directory::new();
            fs::write(dir.0.join("big.c"), &unit).unwrap();
            fs::write(dir.0.join("big.h"), &header).unwrap();
            fs::write(dir.0.join("driver.c"), format!("#include \"big.h\"\n{driver}")).unwrap();
            run_library_driver(&dir, mode, build, &["-Werror"]);
        }
    }
}
