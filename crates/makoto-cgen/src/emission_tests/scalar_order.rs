use super::{program, rust_inline::run};
use crate::{emit_library_bundle, target::Target, Mode};

const ORD: &str = r#"
pub fn index(x: i64, y: i64) -> u32 {
    if x < y { 1 } else if x == y { 2 } else { 3 }
}
"#;
const PAIR: &str = r#"
fn rank(x: u64, y: u64) -> u8 {
    if x < y { 0 } else if x == y { 1 } else { 2 }
}
pub fn compare(a: u64, b: u64, c: u64, d: u64) -> u8 {
    if a == c { rank(b, d) } else { rank(a, c) }
}
"#;
const SIGNED_PAIR: &str = r#"
fn index(x: i32, y: i32) -> u32 {
    if x < y { 1 } else if x == y { 2 } else { 3 }
}
pub fn signed(a: i32, b: i32, c: i32, d: i32) -> u32 {
    if a == c { index(b, d) } else { index(a, c) }
}
"#;
const FOLD: &str = r#"
pub fn key(x: u8, y: u8) -> u8 {
    let a = if x < 128 { 127 - x } else { x };
    let b = if y < 128 { 127 - y } else { y };
    if a < b { 0 } else if a == b { 1 } else { 2 }
}
"#;
const PICK: &str = r#"
fn bump(x: u64) -> u64 { x +% 1 }
pub fn pick(x: u64, b: u64, c: u64, out: &mut u64) -> u32 {
    let a = bump(x);
    if a <= b && a <= c {
        out = a;
        return 0;
    }
    if b <= c {
        out = b;
        return 1;
    }
    out = c;
    2
}
"#;

fn definition(source: &str) -> (String, String) {
    let p = program(&format!("{source} fn main() {{}}"));
    let emit =
        |mode| emit_library_bundle(&p, mode, &["main".into()].into(), Target::Portable).unwrap();
    assert!(emit(Mode::Checked).rust_inline.is_empty());
    let mut entries = emit(Mode::Release).rust_inline;
    assert_eq!(entries.len(), 1);
    entries.pop_first().unwrap()
}

const FLAGGED: &str = r#"
pub fn compare(a: u8, b: i32, c: u64, x: u8, y: i32, z: u64) -> u8 {
    if a < x { return 0; }
    if a > x { return 2; }
    if b < y { return 0; }
    if b > y { return 2; }
    if c < z { return 0; }
    if c > z { 2 } else { 1 }
}
"#;

#[test]
fn flag_order_accepts_boolean_heads_and_preserves_every_byte_rank() {
    let (name, code) = definition(FLAGGED);
    let (short, pair) = definition(
        &FLAGGED
            .replace("compare", "short")
            .replace("b: i32, ", "")
            .replace("y: i32, ", "")
            .replace("if b < y { return 0; }", "")
            .replace("if b > y { return 2; }", ""),
    );
    run(
        "flag-order",
        &format!(
            r#"
        {code}
        {pair}
        fn main() {{
            for a in 0..=255u8 {{ for x in 0..=255u8 {{
                assert_eq!({name}(a,0,0,x,-1,1).cmp(&1), (a,0,0).cmp(&(x,-1,1)));
            }} }}
            let mut ranks = vec![];
            for a in [false,true] {{ for b in [i32::MIN,-1,0,1,i32::MAX] {{
                for c in [0,1,1<<63,u64::MAX] {{ ranks.push((a,b,c)); }}
            }} }}
            for &(a,b,c) in &ranks {{ for &(x,y,z) in &ranks {{
                let order = flag_order_{name}(a,b,c,x,y,z);
                assert_eq!(order, (a,b,c).cmp(&(x,y,z)));
                assert_eq!(order, {name}(a.into(),b,c,x.into(),y,z).cmp(&1));
                assert_eq!(flag_order_{short}(a,c,x,z), (a,c).cmp(&(x,z)));
            }} }}
        }}
    "#
        ),
    );
}

#[test]
fn flag_order_requires_the_complete_lexicographic_chain() {
    for (from, to) in [
        ("a < x", "x < a"),
        ("a > x", "a >= x"),
        ("a: u8", "a: i8"),
        ("b < y", "b < b"),
        ("b > y", "y > b"),
        ("return 0;", "return 1;"),
        ("return 2;", "return 0;"),
        ("c < z", "c <= z"),
        ("c > z", "z > c"),
        ("{ 2 }", "{ 0 }"),
        ("{ 1 }", "{ 2 }"),
        ("if a < x", "if b == 0 { return 1; } if a < x"),
    ] {
        let src = FLAGGED.replace(from, to);
        let src = if to == "a: i8" {
            src.replace("x: u8", "x: i8")
        } else {
            src
        };
        let (_, code) = definition(&src);
        assert!(!code.contains("pub fn flag_order_"), "{code}");
    }
}

#[test]
fn direct_ordering_agrees_with_the_rank_bias_and_excludes_folded_keys() {
    for (ty, source, bias) in [
        ("i64", ORD, 2),
        (
            "u64",
            "pub fn index(x: u64, y: u64) -> u8 { if x < y { 0 } else if x == y { 1 } else { 2 } }",
            1,
        ),
    ] {
        let (symbol, code) = definition(source);
        assert!(code.contains(&format!("pub fn ordering_{symbol}(")));
        run(
            &format!("direct-order-{ty}"),
            &format!(
                r#"
            {code}
            fn main() {{
                let values = [{ty}::MIN, 0, 1, {ty}::MAX / 2, {ty}::MAX];
                for x in values {{ for y in values {{
                    let order = ordering_{symbol}(x, y);
                    assert_eq!(order, x.cmp(&y));
                    assert_eq!({symbol}(x, y) as i8, order as i8 + {bias});
                }} }}
            }}
        "#
            ),
        );
    }
    assert!(!definition(FOLD).1.contains("fn ordering_"));
    assert!(!definition(&ORD.replace("x == y", "x != y"))
        .1
        .contains("fn ordering_"));
}

#[test]
fn pair_selection_preserves_signed_and_unsigned_lexicographic_ranks() {
    let mut rust = String::new();
    for (name, ty, source, bias) in [
        ("unsigned", "u64", PAIR, 1),
        ("signed", "i32", SIGNED_PAIR, 2),
    ] {
        let (symbol, def) = definition(source);
        assert!(def.contains("left.cmp(&right)"), "{def}");
        assert!(def.contains(&format!("pub fn ordering_{symbol}(")));
        assert!(!def.contains("helper"));
        rust.push_str(&def);
        rust.push_str(&format!(
            r#"
fn {name}() {{
    let inputs = [{ty}::MIN, 0, 1, {ty}::MAX / 2, {ty}::MAX / 2 + 1, {ty}::MAX];
    for a in inputs {{ for b in inputs {{ for c in inputs {{ for d in inputs {{
        let want = (a, b).cmp(&(c, d));
        assert_eq!({symbol}(a, b, c, d) as i8, want as i8 + {bias});
        assert_eq!(ordering_{symbol}(a, c, Some((b, d))), want);
        assert_eq!(ordering_{symbol}(a, c, None), (a, a).cmp(&(c, c)));
    }} }} }} }}
}}
"#
        ));
    }
    rust.push_str("fn main() { unsigned(); signed(); }");
    run("pair-order", &rust);
}

/// Two-word orders with their type and the rank of equal keys.
const PAIRS: [(&str, &str, i8); 2] = [(PAIR, "u64", 1), (SIGNED_PAIR, "i32", 2)];

#[test]
fn the_late_entry_leaves_the_selecting_ones_as_they_were() {
    for (source, ty, bias) in PAIRS {
        let (symbol, code) = definition(source);
        let rank = if bias == 1 { "u8" } else { "u32" };
        let expected = format!(
            "\
#[inline(always)]
pub fn ordering_{symbol}(v0: {ty}, v2: {ty}, tails: Option<({ty}, {ty})>) -> ::core::cmp::Ordering {{
    let Some((v1, v3)) = tails else {{ return v0.cmp(&v2); }};
    let tied = v0 == v2;
    let left = if tied {{ v1 }} else {{ v0 }};
    let right = if tied {{ v3 }} else {{ v2 }};
    left.cmp(&right)
}}
#[inline(always)]
#[allow(dead_code)]
pub fn lazy_ordering_{symbol}(v0: {ty}, v2: {ty}, tails: Option<impl FnOnce() -> ({ty}, {ty})>) -> ::core::cmp::Ordering {{
    let order = v0.cmp(&v2);
    let Some(tails) = tails else {{ return order; }};
    if order.is_ne() {{ return order; }}
    let (v1, v3) = tails();
    v1.cmp(&v3)
}}
#[inline(always)]
#[allow(unused_mut, unused_variables, unused_assignments)]
#[allow(clippy::needless_return, clippy::too_many_arguments)]
pub fn {symbol}(v0: {ty}, v1: {ty}, v2: {ty}, v3: {ty}) -> {rank} {{
    let tied = v0 == v2;
    let left = if tied {{ v1 }} else {{ v0 }};
    let right = if tied {{ v3 }} else {{ v2 }};
    (left.cmp(&right) as i8 + {bias}) as {rank}
}}
"
        );
        assert!(code.ends_with(&expected), "{code}");
    }
}

#[test]
fn the_last_words_are_read_once_and_only_on_a_tie() {
    let mut rust = String::new();
    let mut calls = String::new();
    for (source, ty, bias) in PAIRS {
        let (symbol, code) = definition(source);
        rust.push_str(&code);
        rust.push_str(&format!(
            r#"
fn {ty}_words() {{
    let inputs = [{ty}::MIN, {ty}::MIN + 1, 0, 1, {ty}::MAX / 2, {ty}::MAX / 2 + 1, {ty}::MAX - 1, {ty}::MAX];
    for a in inputs {{ for c in inputs {{
        assert_eq!(lazy_ordering_{symbol}(a, c, None::<fn() -> ({ty}, {ty})>), (a, a).cmp(&(c, c)));
        // Words that cannot be read fault exactly where the ranks need them.
        let missing: &[{ty}] = std::hint::black_box(&[]);
        let read = std::panic::catch_unwind(|| lazy_ordering_{symbol}(a, c, Some(|| (missing[0], missing[1]))));
        assert_eq!(read.ok(), if a == c {{ None }} else {{ Some(a.cmp(&c)) }});
        for b in inputs {{ for d in inputs {{
            let mut reads = 0;
            let order = lazy_ordering_{symbol}(a, c, Some(|| {{ reads += 1; (b, d) }}));
            assert_eq!(reads, u32::from(a == c));
            assert_eq!(order, (a, b).cmp(&(c, d)));
            assert_eq!(order, ordering_{symbol}(a, c, Some((b, d))));
            assert_eq!(order as i8 + {bias}, {symbol}(a, b, c, d) as i8);
        }} }}
    }} }}
}}
"#
        ));
        calls.push_str(&format!("{ty}_words(); "));
    }
    rust.push_str(&format!(
        "fn main() {{ std::panic::set_hook(Box::new(|_| {{}})); {calls} }}"
    ));
    run("late-words", &rust);
}

/// Release definitions of a 0.2 program, which can have 128-bit words and marked functions.
fn definitions_02(
    source: &str,
    change: impl FnOnce(&mut makoto_core::Program),
) -> std::collections::BTreeMap<String, String> {
    let mut p = makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2,
        &[(
            "src/main.mkt",
            format!("{source} fn main() {{}}").as_bytes(),
        )],
        &makoto_front::Options {
            package: "cgen-tests".into(),
            granted: None,
        },
        &[],
    )
    .unwrap_or_else(|diagnostics| panic!("{diagnostics:?}\n{source}"))
    .program;
    change(&mut p);
    emit_library_bundle(&p, Mode::Release, &["main".into()].into(), Target::Portable)
        .unwrap()
        .rust_inline
}

/// One text serves all types. A conversion in it, or a case for some widths, would be wrong
/// for the others only.
#[test]
fn late_words_have_the_order_of_every_integer_type() {
    use makoto_core::IntTy;
    let mut rust = String::new();
    let mut calls = String::new();
    for ty in IntTy::ALL_02.map(IntTy::name) {
        let (symbol, code) = definitions_02(&PAIR.replace("u64", ty), |_| {})
            .pop_first()
            .unwrap();
        rust.push_str(&format!(
            r#"
mod words_{ty} {{
{code}
pub fn check() {{
    // Words with equal low halves and words with equal high halves.
    let half = 1 << ({ty}::BITS / 2);
    let inputs = [
        {ty}::MIN, {ty}::MIN + 1, {ty}::MIN + half, 0, 1, half, half + 1,
        {ty}::MAX / 2, {ty}::MAX / 2 + 1, {ty}::MAX - half, {ty}::MAX - 1, {ty}::MAX,
    ];
    for a in inputs {{ for c in inputs {{
        assert_eq!(lazy_ordering_{symbol}(a, c, None::<fn() -> ({ty}, {ty})>), a.cmp(&c));
        for b in inputs {{ for d in inputs {{
            let mut reads = 0;
            let order = lazy_ordering_{symbol}(a, c, Some(|| {{ reads += 1; (b, d) }}));
            assert_eq!((order, reads), ((a, b).cmp(&(c, d)), u32::from(a == c)));
            assert_eq!(ordering_{symbol}(a, c, Some((b, d))), order);
            assert_eq!({symbol}(a, b, c, d) as i8, order as i8 + 1);
        }} }}
    }} }}
}}
}}
"#
        ));
        calls.push_str(&format!("words_{ty}::check(); "));
    }
    rust.push_str(&format!("fn main() {{ {calls} }}"));
    run("late-words-of-every-type", &rust);
}

/// A closure called on a tie is dropped after it, and one that is not called is dropped too.
#[test]
fn an_unread_closure_is_dropped() {
    let (symbol, code) = definition(PAIR);
    run(
        "late-words-dropped",
        &format!(
            r#"
{code}
struct Count<'a>(&'a std::cell::Cell<u32>);
impl Drop for Count<'_> {{ fn drop(&mut self) {{ self.0.set(self.0.get() + 1); }} }}
fn main() {{
    for (a, c) in [(1, 1), (1, 2), (2, 1)] {{
        let drops = std::cell::Cell::new(0);
        let owned = Count(&drops);
        // Moving out of the closure also needs `FnOnce`.
        let order = lazy_ordering_{symbol}(a, c, Some(move || {{ drop(owned); (3, 4) }}));
        assert_eq!((order, drops.get()), ((a, 3).cmp(&(c, 4)), 1));
        let _ = {symbol}(a, 3, c, 4);
        let _ = ordering_{symbol}(a, c, Some((3, 4)));
    }}
}}
"#
        ),
    );
}

#[test]
fn other_guards_and_comparators_with_more_than_a_value_have_no_late_entry() {
    use makoto_core::{Program, TraitContract};
    fn rank(p: &mut Program) -> &mut makoto_core::Func {
        p.fns.iter_mut().find(|f| f.name.name == "rank").unwrap()
    }
    let late = |source: &str, change: fn(&mut Program)| {
        definitions_02(source, change)
            .values()
            .any(|code| code.contains("ordering_"))
    };
    assert!(late(PAIR, |_| {}));
    // Its registers are cleared at its own returns.
    assert!(!late(PAIR, |p| rank(p).clear_registers = true));
    assert!(!late(PAIR, |p| {
        rank(p).trait_contract = Some(TraitContract {
            requires: vec![],
            ensures: vec![],
        });
    }));
    let required = PAIR.replace(
        "fn rank(x: u64, y: u64) -> u8 {",
        "fn rank(x: u64, y: u64) -> u8 requires x < 9 {",
    );
    assert_ne!(required, PAIR);
    assert!(!late(&required, |_| {}));
    // The first two also hold for words that differ. The last can fail.
    for guard in ["a <= c", "a >= c", "a - c == 0"] {
        let changed = PAIR.replace("a == c", guard);
        assert_ne!(changed, PAIR);
        assert!(!late(&changed, |_| {}), "{guard}");
    }
}

#[test]
fn a_last_word_read_without_a_tie_has_no_late_entry() {
    for (from, to) in [
        // The other arm needs a last word, or both arms do.
        ("rank(a, c)", "rank(a, d)"),
        ("rank(a, c)", "rank(b, c)"),
        ("rank(a, c)", "rank(b, d)"),
        // The test itself reads them, or something does before it.
        ("a == c", "b == d"),
        ("a == c", "a == c && b != d"),
        ("a == c", "a == c || d == 0"),
        ("if a == c", "if d == 0 { return 1; } if a == c"),
        ("if a == c", "let e = b / d; if a == c"),
        // A statement without a result. Only the number of statements shows it.
        ("if a == c", "touch(d); if a == c"),
        // A changed word is not the argument. The subtraction can also fault.
        ("rank(b, d)", "rank(b, d - 1)"),
        ("rank(b, d)", "rank(b, d +% 1)"),
        ("rank(b, d)", "rank(b, b)"),
        // Not the order of the first words, or another order of the last ones.
        ("rank(a, c)", "rank(a, a)"),
        ("rank(a, c)", "2"),
        ("rank(b, d)", "1"),
        ("rank(b, d)", "back(b, d)"),
        ("rank(a, c)", "back(a, c)"),
        ("rank(b, d)", "wide(b, d)"),
        // Words of the caller that are slices, which it reads at a subscript.
        ("b: u64, c: u64, d: u64", "bs: &[u64], c: u64, ds: &[u64]"),
        // Another number of words.
        ("d: u64", "d: u64, e: u64"),
    ] {
        let changed = PAIR.replace(from, to);
        assert_ne!(changed, PAIR);
        let changed = if to.contains("&[u64]") {
            changed.replace("rank(b, d)", "rank(bs[0], ds[0])")
        } else {
            changed
        };
        let source = format!(
            "{changed}
            fn back(x: u64, y: u64) -> u8 {{ if y < x {{ 0 }} else if x == y {{ 1 }} else {{ 2 }} }}
            fn wide(x: u64, y: u64) -> u8 {{ if x <= y {{ 0 }} else if x == y {{ 1 }} else {{ 2 }} }}
            fn touch(x: u64) {{}}
            fn main() {{}}"
        );
        let p = program(&source);
        let library =
            emit_library_bundle(&p, Mode::Release, &["main".into()].into(), Target::Portable)
                .unwrap();
        for code in library.rust_inline.values() {
            assert!(!code.contains("ordering_"), "{changed}\n{code}");
        }
    }
    // One word has no last word. Keys with a reversed half need their own map.
    let folded = FOLD.replace("pub fn key", "fn key")
        + "pub fn pair(a: u8, b: u8, c: u8, d: u8) -> u8 { if a == c { key(b, d) } else { key(a, c) } }";
    for source in [ORD, FLAGGED, FOLD, PICK, &folded] {
        assert!(!definition(source).1.contains("lazy_ordering_"), "{source}");
    }
}

#[test]
fn pair_selection_checks_guard_callee_arguments_and_result() {
    for (from, to) in [
        ("a == c", "a != c"),
        ("a == c", "a == d"),
        ("rank(b, d)", "rank(d, b)"),
        ("rank(b, d)", "rank(b, c)"),
        ("rank(a, c)", "rank(c, a)"),
        ("rank(a, c)", "rank(a, c) +% 1"),
        ("x < y", "x > y"),
        ("{ 2 }", "{ 4 }"),
        ("rank(b, d)", "other(b, d)"),
    ] {
        let changed = PAIR.replace(from, to);
        assert_ne!(changed, PAIR);
        let (_, def) = definition(&format!("{changed} fn other(x: u64, y: u64) -> u8 {{ 0 }}"));
        assert!(!def.contains("let tied ="), "{changed}\n{def}");
        assert!(!def.contains("pub fn ordering_"));
    }
}

#[test]
fn compiled_ranks_and_stable_argmin_match_independent_oracles() {
    let mut rust = String::new();
    for (code, source, marker) in [
        ("index", ORD, "v0.cmp(&v1)"),
        ("key", FOLD, "v1.cmp(&v0)"),
        ("pick", PICK, "best.1"),
    ] {
        let (name, def) = definition(source);
        assert!(def.contains(marker), "{def}");
        rust.push_str(&def);
        rust.push_str(&format!("\nuse {name} as {code};\n"));
    }
    rust.push_str(
        r#"
fn main() {
    let values = [i64::MIN, -1, 0, 1, i64::MAX];
    for x in values {
        for y in values {
            assert_eq!(index(x, y), if x < y { 1 } else if x == y { 2 } else { 3 });
        }
    }
    let map = |x: u8| if x < 128 { 127 - x } else { x };
    for x in 0..=u8::MAX {
        for y in 0..=u8::MAX {
            assert_eq!(key(x, y), (map(x).cmp(&map(y)) as i8 + 1) as u8);
        }
    }
    let costs = [0, 1, 2, u64::MAX - 1, u64::MAX];
    for a in costs {
        for b in costs {
            for c in costs {
                let values = [a, b, c];
                let min = *values.iter().min().unwrap();
                let first = values.iter().position(|v| *v == min).unwrap();
                let mut out = 42;
                let tag = pick(a.wrapping_sub(1), b, c, &mut out);
                assert_eq!((tag as usize, out), (first, min));
            }
        }
    }
}
"#,
    );
    run("scalar-order", &rust);
}

#[test]
fn different_splits_ranks_guards_and_outputs_keep_their_original_blocks() {
    for (source, marker, changes) in [
        (
            ORD,
            ".cmp(",
            &[
                ("x < y", "x <= y"),
                ("x == y", "x != y"),
                ("{ 3 }", "{ 4 }"),
            ][..],
        ),
        (
            FOLD,
            ".cmp(",
            &[
                ("x < 128", "x < 127"),
                ("127 - y", "128 - y"),
                ("else { y }", "else { x }"),
                ("a == b", "x == b"),
                ("{ 0 }", "{ 2 }"),
            ][..],
        ),
        (
            PICK,
            "best.1",
            &[
                ("a <= b", "a < b"),
                ("a <= c", "b <= c"),
                ("b <= c", "b < c"),
                ("&&", "||"),
                ("out = a", "out = c"),
                ("out = c", "out = b"),
                ("return 1", "return 0"),
                ("out = b;", "out = b; out = c;"),
            ][..],
        ),
    ] {
        for &(from, to) in changes {
            let changed = source.replace(from, to);
            assert_ne!(source, changed);
            let (_, def) = definition(&changed);
            assert!(!def.contains(marker), "{changed}\n{def}");
        }
    }
}
