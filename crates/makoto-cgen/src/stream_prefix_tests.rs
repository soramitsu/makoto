//! The analysis itself, compared with an exact evaluation of the loop heads that it reads.
use super::*;
use num_bigint::BigInt;

const BITS: [(&str, u32, bool); 9] = [
    ("u8", 8, false),
    ("u16", 16, false),
    ("u32", 32, false),
    ("u64", 64, false),
    ("usize", 64, false),
    ("u128", 128, false),
    ("i32", 32, true),
    ("i64", 64, true),
    ("i128", 128, true),
];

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

fn first_loop(block: &[Stmt]) -> Option<(&[Stmt], &Operand, &[Stmt])> {
    block.iter().find_map(|stmt| match &stmt.kind {
        StmtKind::While {
            head, cond, body, ..
        } => Some((head.as_slice(), cond, body.as_slice())),
        _ => None,
    })
}

fn plan(program: &Program) -> Option<Plan> {
    let func = program
        .fns
        .iter()
        .find(|f| f.name.to_string().ends_with("shape"))
        .unwrap();
    let (head, cond, body) = first_loop(func.body.as_deref().unwrap()).unwrap();
    analyze(program, func, head, cond, body)
}

/// A loop over equal bytes whose head also tests `test`. `before` can bind its operands.
fn shape(before: &str, test: &str) -> Program {
    program(&format!(
        "type Small = usize where self <= 1000;
        struct Pair {{ first: usize, second: u32 }}
        pub fn shape(a: &[u8], b: &[u8], i0: usize, n: usize, k: usize, r: &mut usize, q: &Pair) -> usize {{
            let mut i = i0;
            {before}
            while i < a.len() && i < b.len() && {test} decreases a.len() - i {{
                if a[i] != b[i] {{ return i; }}
                i += 1;
            }}
            i
        }}
        fn main() {{}}"
    ))
}

/// The parameters of `shape` by position, and the cursor.
struct Entry([u64; 7]);

impl Entry {
    const LEN: u64 = 40;

    fn sum(&self, sum: &Sum, cursor: LocalId) -> u64 {
        sum.terms.iter().fold(sum.constant, |total, (term, k)| {
            let value = match term {
                Term::Local(id) if *id == cursor => self.0[2],
                Term::Local(id) => self.0[id.index()],
                Term::Field(_) => self.0[6],
                Term::Length(_) => Self::LEN,
                Term::Middle(_) => panic!("the skip never halves an interval"),
            };
            total.wrapping_add(k.wrapping_mul(value))
        })
    }

    /// The number of iterations that the emitters compare at once.
    fn shared(&self, plan: &Plan) -> u64 {
        let [(cursor, 1)] = plan.cursors[..] else {
            panic!("one cursor counts up")
        };
        let distance = |l: &Limit| {
            let (low, high) = (self.sum(&l.low, cursor), self.sum(&l.high, cursor));
            if l.ordered {
                high.saturating_sub(low)
            } else {
                high.wrapping_sub(low)
            }
        };
        plan.limits.iter().map(distance).min().unwrap()
    }
}

/// An operand after its conversion to a type, or `None` if the conversion loses its value.
fn converted(value: &BigInt, ty: &str, wrapping: bool) -> Option<BigInt> {
    let Some((_, bits, signed)) = BITS.iter().find(|(name, ..)| *name == ty) else {
        let negative = value.sign() == num_bigint::Sign::Minus;
        return (ty == "BigInt" || !negative).then(|| value.clone());
    };
    let modulus = BigInt::from(1) << *bits;
    let half: BigInt = &modulus >> 1;
    let low = if *signed { -half } else { BigInt::from(0) };
    let mut wrapped = (value - &low) % &modulus;
    if wrapped.sign() == num_bigint::Sign::Minus {
        wrapped += &modulus;
    }
    let wrapped = wrapped + low;
    (wrapping || wrapped == *value).then_some(wrapped)
}

#[test]
fn a_skip_never_passes_the_exact_end_of_a_limit() {
    let interesting = [
        0u64,
        1,
        2,
        3,
        5,
        7,
        8,
        20,
        39,
        40,
        41,
        100,
        127,
        128,
        129,
        255,
        256,
        257,
        65_535,
        65_536,
        1 << 31,
        1 << 32,
        (1 << 32) + 7,
        1 << 63,
        (1 << 63) + 3,
        u64::MAX - 20,
        u64::MAX - 1,
        u64::MAX,
    ];
    let types = BITS
        .iter()
        .map(|(name, ..)| *name)
        .chain(["BigInt", "BigUint"]);
    let mut state = 88172645463325252u64;
    let mut next = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % n as u64) as usize
    };
    let mut accepted = Vec::new();
    for ty in types {
        let big = ty.starts_with("Big");
        for wrapping in [false, true] {
            if big && wrapping {
                continue;
            }
            let (cast, mark) = if wrapping { ("as%", "%") } else { ("as", "") };
            for (form, left, op, right) in [
                ("plain", 0, "<", 0),
                ("sum below", 1, "<", 0),
                ("difference above", 0, "<", 2),
                ("sum reversed", 0, ">", 1),
                ("sum differs", 1, "!=", 0),
            ] {
                let side = |x: &str, with: i32| match with {
                    0 => format!("({x} {cast} {ty})"),
                    1 => format!("(({x} {cast} {ty}) +{mark} (k {cast} {ty}))"),
                    _ => format!("(({x} {cast} {ty}) -{mark} (k {cast} {ty}))"),
                };
                let (x, y) = if op == ">" { ("n", "i") } else { ("i", "n") };
                let test = format!("{} {op} {}", side(x, left), side(y, right));
                let Some(plan) = plan(&shape("", &test)) else {
                    continue;
                };
                accepted.push(format!("{ty} {cast} {form}"));
                assert_eq!(plan.limits.len(), 3, "{test}");
                for _ in 0..600 {
                    let mut pick = |near: usize| {
                        if near == 0 {
                            interesting[next(interesting.len())]
                        } else {
                            next(near) as u64
                        }
                    };
                    let (start, n, k) = (pick(41), pick(0), pick(0));
                    // The exact values of the original head, which a fault also ends.
                    let holds = |i: u64| {
                        let value = |x: u64, with: i32| {
                            let x = converted(&x.into(), ty, wrapping)?;
                            let k = converted(&k.into(), ty, wrapping)?;
                            match with {
                                0 => Some(x),
                                1 => converted(&(x + k), ty, wrapping),
                                _ => converted(&(x - k), ty, wrapping),
                            }
                        };
                        let (x, y) = if op == ">" { (n, i) } else { (i, n) };
                        let (x, y) = (value(x, left)?, value(y, right)?);
                        Some(match op {
                            "<" => x < y,
                            ">" => x > y,
                            _ => x != y,
                        })
                    };
                    let entry = Entry([0, 0, start, n, k, 0, 0]);
                    let shared = entry.shared(&plan);
                    for i in start..start.saturating_add(shared) {
                        match holds(i) {
                            Some(true) => {}
                            Some(false) => panic!("{test}: i0 = {start}, n = {n}, k = {k}"),
                            // No proof admits this entry.
                            None => break,
                        }
                    }
                }
            }
        }
    }
    // Only these types have the arithmetic of the sums.
    let expected: Vec<_> = ["u64", "usize"]
        .iter()
        .flat_map(|ty| {
            ["as", "as%"].into_iter().flat_map(move |cast| {
                [
                    "plain",
                    "sum below",
                    "difference above",
                    "sum reversed",
                    "sum differs",
                ]
                .map(|form| format!("{ty} {cast} {form}"))
            })
        })
        .collect();
    assert_eq!(accepted, expected);
}

#[test]
fn a_value_keeps_its_sum_only_in_an_unsigned_64_bit_type() {
    // The bindings, the test and whether the analysis can follow it.
    let cases = [
        (
            "a widened limit",
            "let m = (n % 100) as u32;",
            "i < (m as usize)",
            true,
        ),
        (
            "a widened u64",
            "let m = (n % 100) as u8;",
            "(i as u64) < (m as u64)",
            true,
        ),
        ("a borrowed limit", "", "i < r", true),
        ("a field", "", "i < q.first", true),
        ("a narrow field", "", "i < (q.second as usize)", true),
        (
            "a refined limit",
            "let m: Small = n % 1000;",
            "i < m",
            false,
        ),
        (
            "a sum in 32 bits",
            "let m = (n % 100) as u32;",
            "i < ((m +% 7) as usize)",
            false,
        ),
        ("a limit in 32 bits", "", "(i as% u32) < (n as% u32)", false),
        ("a truncated sum", "", "((i +% k) as% u32) < 100", false),
        ("a truncated limit", "", "i < ((n as% u32) as usize)", false),
        ("a signed limit", "", "(i as% i64) < (n as% i64)", false),
        (
            "a signed round trip",
            "",
            "i < (((n as% i64) -% 3) as% usize)",
            false,
        ),
        (
            "a wide difference",
            "",
            "(i as u128) < (n as u128) -% (k as u128)",
            false,
        ),
        (
            "a wide signed difference",
            "",
            "(i as i128) < (n as i128) - (k as i128)",
            false,
        ),
        (
            "a wide round trip",
            "",
            "i < (((n as u128) +% (k as u128)) as% usize)",
            false,
        ),
        (
            "an exact difference",
            "",
            "(i as BigInt) < (n as BigInt) - (k as BigInt)",
            false,
        ),
        (
            "an exact sum",
            "",
            "(i as BigUint) + (k as BigUint) < (n as BigUint)",
            false,
        ),
        (
            "an exact product",
            "",
            "(i as BigUint) * 4 < (n as BigUint)",
            false,
        ),
        (
            "an exact literal",
            "",
            "(i as BigInt) - 5 < (n as BigInt)",
            false,
        ),
        (
            "an exact narrow limit",
            "let m = n as% u32;",
            "(i as BigInt) < (m as BigInt) - 5",
            false,
        ),
        (
            "an exact value",
            "let m = n as BigInt;",
            "(i as BigInt) + 1 < m",
            false,
        ),
        (
            "a conversion of a sum",
            "",
            "((i +% k) as BigInt) < (n as BigInt)",
            false,
        ),
        ("a bit pattern", "", "i < (n & 15)", false),
        ("a complement", "", "i < !n", false),
        ("a remainder", "", "i < n % 7", false),
    ];
    for (name, before, test, follows) in cases {
        let found = plan(&shape(before, test)).is_some();
        assert_eq!(found, follows, "{name}: {test}");
    }
}
