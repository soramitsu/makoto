//! Loops over flat buffers give the interpreter's results after the release rewrites.
//!
//! The interpreter runs the checked program and is the reference. Every input stays
//! within the slices, since the interpreter faults where a release build has no result.
mod common;
use makoto_cgen::{Mode, emit_library_bundle, target::Target};
use makoto_core::{FnId, IntTy, Program};
use makoto_front::{LanguageProfile, Options, check_linked_package_as};
use makoto_interp::{Interpreter, Outcome, Value};
use std::{fmt::Write, fs, process::Command};

const SOURCE: &str = "
pub fn order(p: &[u8], a: usize, m: usize, b: usize, n: usize) -> usize {
    let mut i = 0usize;
    while i < m && i < n decreases m - i {
        if p[a + i] < p[b + i] { return 0; }
        if p[a + i] > p[b + i] { return 2; }
        i += 1;
    }
    if i < m { return 2; }
    if i < n { return 0; }
    1
}
pub fn equal(p: &[u8], a: usize, m: usize, b: usize, n: usize) -> usize {
    if m != n { return 0; }
    let mut i = 0usize;
    while i < n decreases n - i {
        if p[a + i] != p[b + i] { return 0; }
        i += 1;
    }
    1
}
pub fn shared(p: &[u8], a: usize, m: usize, b: usize, n: usize) -> usize {
    let mut i = 0usize;
    while i < m && i < n && p[a + i] == p[b + i] decreases m - i { i += 1; }
    i
}
pub fn filter(out: &mut [u32], x: &[u32], y: &[u32], limit: u32) -> usize {
    let mut i = 0usize;
    let mut k = 0usize;
    while i < x.len() decreases x.len() - i {
        let v = x[i];
        if v < limit { out[k] = v; k += 1; }
        i += 1;
    }
    k
}
pub fn intersect(out: &mut [u32], x: &[u32], y: &[u32], limit: u32) -> usize {
    let mut i = 0usize;
    let mut j = 0usize;
    let mut k = 0usize;
    while i < x.len() && j < y.len() decreases (x.len() - i) + (y.len() - j) {
        let v = x[i];
        let w = y[j];
        if v == w { out[k] = v; k += 1; }
        if v <= w { i += 1; }
        if w <= v { j += 1; }
    }
    k
}
pub fn merge(out: &mut [u32], x: &[u32], y: &[u32], limit: u32) -> usize {
    let mut i = 0usize;
    let mut j = 0usize;
    let mut k = 0usize;
    while i < x.len() && j < y.len() decreases (x.len() - i) + (y.len() - j) {
        if x[i] <= y[j] { out[k] = x[i]; i += 1; } else { out[k] = y[j]; j += 1; }
        k += 1;
    }
    while i < x.len() decreases x.len() - i { out[k] = x[i]; k += 1; i += 1; }
    while j < y.len() decreases y.len() - j { out[k] = y[j]; k += 1; j += 1; }
    k
}
pub fn search(out: &mut [u32], x: &[u32], y: &[u32], limit: u32) -> usize {
    let mut lo = 0usize;
    let mut hi = x.len() / 2;
    while lo < hi decreases hi - lo {
        let mid = lo + (hi - lo) / 2;
        if x[mid * 2 + 1] < limit { lo = mid + 1; } else { hi = mid; }
    }
    lo
}
";

/// Wide integers select the 0.2 conventions for the whole program. The limits of the first
/// three loops have no 64-bit value for some arguments.
const WIDE: &str = "
pub fn wide(x: u64) -> u64 { (((x as u128) *% (x as u128)) >> 64) as u64 }
pub fn below(p: &[u8], a: usize, m: usize, b: usize, n: usize) -> usize {
    let mut i = 0usize;
    while a + i < p.len() && b + i < p.len() && (i as BigInt) < (m as BigInt) - (n as BigInt)
        decreases p.len() - i
    {
        if p[a + i] != p[b + i] { return i; }
        i += 1;
    }
    i + 1000
}
pub fn above(p: &[u8], a: usize, m: usize, b: usize, n: usize) -> usize {
    let mut i = 0usize;
    while a + i < p.len() && b + i < p.len() decreases p.len() - i {
        if (i as BigUint) + (n as BigUint) >= (m as BigUint) { return i + 2000; }
        if p[a + i] < p[b + i] { return 3; }
        if p[a + i] > p[b + i] { return 5; }
        i += 1;
    }
    i + 1000
}
pub fn wider(p: &[u8], a: usize, m: usize, b: usize, n: usize) -> usize {
    let mut i = 0usize;
    while a + i < p.len() && b + i < p.len() && (i as i128) < (m as i128) - (n as i128)
        decreases p.len() - i
    {
        if p[a + i] != p[b + i] { return i; }
        i += 1;
    }
    i + 1000
}
pub fn beside(p: &[u8], a: usize, m: usize, b: usize, n: usize) -> usize {
    let mut i = 0usize;
    while a + i < p.len() && b + i < p.len() decreases p.len() - i {
        let other = p[i];
        let first = p[0];
        if p[a + i] != p[b + i] { return i * 65536 + (other as usize) * 256 + (first as usize); }
        i += 1;
    }
    i + 1000
}
";

fn program(source: &str) -> Program {
    check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", source.as_bytes())],
        &Options {
            package: "loops".into(),
            granted: None,
        },
        &[],
    )
    .unwrap()
    .program
}

struct Random(u64);

impl Random {
    fn next(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

fn ints<T: Copy + Into<i128>>(values: &[T], ty: IntTy) -> Value {
    Value::Array(values.iter().map(|v| Value::Int((*v).into(), ty)).collect())
}

/// Two ranges of one buffer. The second often repeats the first with one changed byte.
fn ranges(random: &mut Random, round: usize) -> (Vec<u8>, [usize; 4]) {
    let half = [
        0, 1, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 40, 63, 64, 65, 70,
    ][round % 18];
    let mut p: Vec<u8> = (0..half)
        .map(|_| [0, 1, 127, 128, 255][random.next(5)])
        .collect();
    p.extend_from_within(..);
    if half != 0 && round % 3 != 0 {
        let at = half + random.next(half);
        p[at] = random.next(256) as u8;
    }
    let short = random.next(half + 1);
    let [a, m, b, n] = match round % 7 {
        0 => [0, half, half, short],
        1 => [0, short, half, half],
        // Overlapping and identical ranges, and empty ranges at the end.
        2 => [short, p.len() - short, 0, p.len()],
        3 => [short, half, short, half],
        4 => [p.len(), 0, 0, half],
        5 => [usize::MAX, 0, half, 0],
        _ => [0, half, half, half],
    };
    (p, [a, m, b, n])
}

fn sorted(random: &mut Random, n: usize) -> Vec<u32> {
    let mut last = 0u32;
    (0..n)
        .map(|_| {
            last = last.saturating_add([0, 1, 2, u32::MAX / 16][random.next(4)]);
            last
        })
        .collect()
}

/// Reads each case from the input and gives every slice exactly its own storage. An empty
/// slice borrows one live element, as the generated code requires.
const DRIVER: &str = r#"
#include <stdio.h>
static unsigned long long number(void) {
    unsigned long long n;
    if (scanf("%llu", &n) != 1) exit(3);
    return n;
}
int main(void) {
    for (unsigned long long id; scanf("%llu", &id) == 1;) {
        if (id < COUNT) {
            mk_slice_uint8_t p = {NULL, number()};
            p.data = calloc(p.len + !p.len, 1);
            for (uint64_t i = 0; i < p.len; i++) p.data[i] = (uint8_t)number();
            uint64_t a = number(), m = number(), b = number(), n = number();
            uint64_t (*const f[])(mk_slice_uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t) = {BYTES};
            printf("%llu\n", (unsigned long long)f[id](&p, a, m, b, n));
            free(p.data);
        } else {
            mk_slice_uint32_t s[3];
            for (int k = 0; k < 3; k++) {
                s[k].len = number();
                s[k].data = calloc(s[k].len + !s[k].len, sizeof *s[k].data);
                for (uint64_t i = 0; i < s[k].len; i++) s[k].data[i] = (uint32_t)number();
            }
            uint32_t limit = (uint32_t)number();
            uint64_t (*const f[])(mk_slice_uint32_t *, mk_slice_uint32_t *, mk_slice_uint32_t *, uint32_t) = {WORDS};
            printf("%llu", (unsigned long long)f[id - COUNT](&s[0], &s[1], &s[2], limit));
            for (uint64_t i = 0; i < s[0].len; i++) printf(" %u", s[0].data[i]);
            puts("");
            for (int k = 0; k < 3; k++) free(s[k].data);
        }
    }
    return 0;
}
"#;

/// The first three are in every program, and the others only beside wide integers.
const BYTES: [&str; 7] = [
    "order", "equal", "shared", "below", "above", "wider", "beside",
];
const WORDS: [&str; 4] = ["filter", "intersect", "merge", "search"];

/// The words of the driver's input for some integers, after their number.
fn list<T: ToString>(values: &[T]) -> String {
    let words: Vec<_> = [values.len().to_string()]
        .into_iter()
        .chain(values.iter().map(T::to_string))
        .collect();
    words.join(" ")
}

#[test]
fn release_loops_return_what_the_interpreter_returns() {
    let dir = common::Dir::new("byte-loops");
    for (source, bytes) in [
        (SOURCE.to_owned(), &BYTES[..3]),
        (format!("{SOURCE}{WIDE}"), &BYTES[..]),
    ] {
        let count = bytes.len();
        let p = program(&format!("{source}\nfn main() {{}}"));
        let find =
            |name: &str| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
        let names = [bytes, &WORDS[..]].concat();
        let mut random = Random(88172645463325252);
        let mut runs: Vec<Vec<(Vec<Value>, Vec<_>)>> = vec![Vec::new(); names.len()];
        let mut cases = Vec::new();
        for round in 0..756 {
            let (bytes, bounds) = ranges(&mut random, round);
            for id in 0..count {
                let mut bounds = bounds;
                if id >= 3 {
                    let far = [0, 1, 3, 8, 21, 64, 65, 1 << 63, usize::MAX - 5, usize::MAX];
                    bounds[1] = far[random.next(10)];
                    bounds[3] = far[random.next(10)];
                }
                let args = bounds.map(|n| Value::Int(n as i128, IntTy::Usize));
                runs[id].push((
                    [ints(&bytes, IntTy::U8)].into_iter().chain(args).collect(),
                    Vec::new(),
                ));
                cases.push((
                    id,
                    format!(
                        "{} {}",
                        list(&bytes),
                        bounds.map(|n| n.to_string()).join(" ")
                    ),
                ));
            }
            let lens = [round % 19, random.next(19)];
            let (x, y) = (sorted(&mut random, lens[0]), sorted(&mut random, lens[1]));
            let limit = x.get(random.next(19)).copied().unwrap_or(u32::MAX);
            for (i, room) in [x.len(), x.len().min(y.len()), x.len() + y.len(), 0]
                .into_iter()
                .enumerate()
            {
                // The exact room is the smallest that the entry test can accept.
                for spare in [0, 3] {
                    let out = vec![7u32; room + spare];
                    let id = count + i;
                    let args = [&out, &x, &y].map(|v| ints(v, IntTy::U32));
                    let args = args
                        .into_iter()
                        .chain([Value::Int(limit.into(), IntTy::U32)])
                        .collect();
                    runs[id].push((args, Vec::new()));
                    cases.push((
                        id,
                        format!("{} {} {} {limit}", list(&out), list(&x), list(&y)),
                    ));
                }
            }
        }
        let interpreter = Interpreter::new(&p).unwrap();
        let mut results: Vec<_> = names
            .iter()
            .zip(&runs)
            .map(|(name, inputs)| {
                interpreter
                    .run_function_batch(find(name), inputs)
                    .unwrap()
                    .into_iter()
            })
            .collect();
        let expected: Vec<String> = cases
            .iter()
            .map(|(id, input)| {
                let run = results[*id].next().unwrap();
                let Outcome::Returned(Value::Int(result, _)) = run.outcome else {
                    panic!("{} {input}: {:?}", names[*id], run.outcome)
                };
                assert!(
                    run.violations.is_empty() && run.conformance.is_empty(),
                    "{} {input}",
                    names[*id]
                );
                let mut line = result.to_string();
                if let Some(Some(Value::Array(out))) = run.referents.first() {
                    for value in out {
                        let Value::Int(value, _) = value else {
                            panic!("{value:?}")
                        };
                        write!(line, " {value}").unwrap();
                    }
                }
                line
            })
            .collect();

        let c = emit_library_bundle(&p, Mode::Release, &["main".into()].into(), Target::Portable)
            .unwrap()
            .source;
        for helper in ["mk_order_bytes(", "mk_same_bytes(", "mk_shared_bytes("] {
            // One definition and at least one use.
            assert!(c.matches(helper).count() > 1, "{helper}");
        }
        let table = |names: &[&str]| {
            names
                .iter()
                .map(|n| format!("mk_fn{}", find(n).0))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let driver = DRIVER
            .replace("COUNT", &count.to_string())
            .replace("BYTES", &table(bytes))
            .replace("WORDS", &table(&WORDS));
        let path = dir.path().join("case.c");
        fs::write(&path, format!("{c}\n{driver}")).unwrap();
        let input = dir.path().join("cases.txt");
        fs::write(
            &input,
            cases
                .iter()
                .map(|(id, text)| format!("{id} {text}\n"))
                .collect::<String>(),
        )
        .unwrap();
        for flags in [["-O2", "-fwrapv"], ["-O1", "-fsanitize=address,undefined"]] {
            let exe = dir.path().join("case");
            let build = Command::new("cc")
                .args(["-std=c11", "-fno-strict-aliasing"])
                .args(flags)
                .arg(&path)
                .arg("-o")
                .arg(&exe)
                .output()
                .unwrap();
            assert!(
                build.status.success(),
                "{}",
                String::from_utf8_lossy(&build.stderr)
            );
            let out = Command::new(&exe)
                .stdin(fs::File::open(&input).unwrap())
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            let actual = String::from_utf8(out.stdout).unwrap();
            assert_eq!(actual.lines().count(), expected.len());
            for ((actual, expected), (id, input)) in actual.lines().zip(&expected).zip(&cases) {
                assert_eq!(actual, expected, "{} {input}", names[*id]);
            }
        }
    }
}
