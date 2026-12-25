use super::{program, rust_inline::run};
use crate::{Mode, emit_library_bundle, target::Target};

fn emit(source: &str) -> (String, String) {
    let p = program(&format!("{source}\nfn main() {{}}"));
    let modules = ["main".into()].into();
    let bundle = |mode| emit_library_bundle(&p, mode, &modules, Target::Portable).unwrap();
    let checked = bundle(Mode::Checked);
    assert!(checked.rust_inline.is_empty());
    let release = bundle(Mode::Release);
    assert_eq!(checked.header, release.header);
    release.rust_inline.into_iter().next().unwrap()
}

#[test]
fn guarded_successors_accept_a_checked_slot_and_any_end() {
    let source = "pub fn adjacent(i: u64, n: u64) -> u8 {
        if i < n && i + 1 == n { 1 } else { 0 }
    }";
    let mut checks = String::new();
    for ty in ["u8", "u16", "u32", "u64"] {
        let (name, code) = emit(&source.replace("u64", ty));
        assert!(code.contains("fn precedes("), "{code}");
        assert!(code.contains("end.saturating_sub(index) == 1"), "{code}");
        assert_eq!(code.contains("vqsubq_u64"), ty == "u64");
        if ty == "u64" {
            assert!(code.contains(r#"target_feature = "neon""#));
            assert!(code.contains(r#"target_endian = "little""#));
            assert!(code.contains("vshr_n_u8::<7>(vqtbl1_u8(low, vcreate_u8(0x0f07)))"));
            assert!(code.contains("vshr_n_u8::<7>(vqtbl2_u8(both, vcreate_u8(0x1f17_0f07)))"));
        }
        checks.push_str(&format!(
            r#"{{
            {code}
            use slot_{name}::Slot;
            assert_eq!(Slot::check([]), [false; 0]);
            fn check_order<const N: usize>() {{
                for hit in 0..N {{
                    let pairs: [({ty}, {ty}); N] = std::array::from_fn(|i|
                        if i == hit {{ ({ty}::MAX - 1, {ty}::MAX) }}
                        else if i % 2 == 0 {{ ({ty}::MAX, 0) }}
                        else {{ (0, 2) }});
                    assert_eq!(Slot::check(pairs), std::array::from_fn(|i| i == hit));
                }}
            }}
            check_order::<1>(); check_order::<2>(); check_order::<3>();
            check_order::<4>(); check_order::<7>(); check_order::<8>();
            check_order::<15>(); check_order::<16>(); check_order::<17>();
            check_order::<31>(); check_order::<32>(); check_order::<33>();
            check_order::<63>(); check_order::<64>(); check_order::<65>();
            let values = || (0..=255{ty}).chain([{ty}::MAX - 1, {ty}::MAX]);
            for i in values() {{
                let slot = Slot::new(i);
                assert_eq!(slot.is_some(), i != {ty}::MAX);
                for n in values() {{
                    let test = slot.is_some_and(|x| x.precedes(n));
                    assert_eq!(test, (i as u128) + 1 == n as u128);
                    assert_eq!({name}(i, n), u8::from(test));
                    let two = [(i, n), (n, i)];
                    assert_eq!(Slot::check(two), two.map(|(a, b)| a as u128 + 1 == b as u128));
                    let four = [(i, n), ({ty}::MAX, 0), (n, i), ({ty}::MAX - 1, {ty}::MAX)];
                    assert_eq!(Slot::check(four), four.map(|(a, b)| a as u128 + 1 == b as u128));
                    let pairs = [(i, n), (n, i), ({ty}::MAX, 0), (0, 1), (i, i)];
                    assert_eq!(Slot::check(pairs),
                        pairs.map(|(a, b)| a as u128 + 1 == b as u128));
                    let block = [(i, n), (n, i), ({ty}::MAX, 0), (0, 1),
                        (i, i), (n, n), (0, n), ({ty}::MAX - 1, {ty}::MAX)];
                    assert_eq!(Slot::check(block),
                        block.map(|(a, b)| a as u128 + 1 == b as u128));
                }}
            }}
        }}"#
        ));
    }
    run("guarded-successors", &format!("fn main() {{ {checks} }}"));
    for (from, to) in [
        ("i < n", "i <= n"),
        ("i < n", "n < i"),
        ("&&", "||"),
        ("i + 1", "i + 2"),
        ("i + 1", "n + 1"),
        ("i + 1", "i +% 1"),
        ("== n", "== i"),
        ("== n", "!= n"),
        ("{ 1 }", "{ 0 }"),
        ("{ 0 }", "{ 2 }"),
        ("u64", "i64"),
    ] {
        let changed = source.replace(from, to);
        let code = emit(&changed).1;
        assert!(!code.contains("fn precedes("), "{changed}");
        assert!(!code.contains("fn check<const N:"), "{changed}");
    }
}

#[test]
fn ordering_predicates_preserve_the_three_byte_tags() {
    for tag in 0..=2 {
        let (name, code) = emit(&format!(
            "pub fn tag(x: u8) -> u8 {{ if x == {tag} {{ 1 }} else {{ 0 }} }}"
        ));
        run(
            &format!("order-predicate-{tag}"),
            &format!(
                r#"
                {code}
                fn main() {{
                    use ::core::cmp::Ordering::*;
                    for (n, order) in [Less, Equal, Greater].into_iter().enumerate() {{
                        let yes = order_{name}(order);
                        assert_eq!(yes, n == {tag});
                        assert_eq!(yes, predicate_{name}(n as u8));
                    }}
                    for n in 0..=255u8 {{
                        assert_eq!({name}(n), u8::from(n == {tag}));
                    }}
                }}
            "#
            ),
        );
    }
    for source in [
        "pub fn t(x: u16) -> u8 { if x == 0 { 1 } else { 0 } }",
        "pub fn t(x: u8) -> u8 { if x == 3 { 1 } else { 0 } }",
        "pub fn t(x: u8) -> u8 { if x != 0 { 1 } else { 0 } }",
        "pub fn t(x: u8) -> u8 { if x == 0 { 0 } else { 1 } }",
        "pub fn t(x: u8, y: u8) -> u8 { if x == y { 1 } else { 0 } }",
    ] {
        assert!(!emit(source).1.contains("pub fn order_"), "{source}");
    }
}

#[test]
fn checked_decrements_require_all_guards_and_both_return_values() {
    let room = "pub fn room(x: u32) -> u32 { if x < 17 { return u32::MAX; } x - 17 }";
    let reduce = "pub fn reduce(x: u64, y: u64, z: u64) -> u64 {
        if x == 0 || y != x || z == 0 { return z; } z - 1
    }";
    let (a, first) = emit(room);
    let (b, second) = emit(reduce);
    assert!(first.contains("v0.checked_sub(17u32)"));
    assert!(second.contains("fn reduced_"));
    run(
        "checked-decrements",
        &format!(
            r#"
        {first}
        {second}
        fn main() {{
            for x in [0, 1, 16, 17, 18, u32::MAX] {{
                assert_eq!(checked_{a}(x), x.checked_sub(17));
                assert_eq!(checked_{a}(x).unwrap_or(u32::MAX), {a}(x));
            }}
            let values = [0, 1, 2, 1 << 63, u64::MAX];
            for x in values {{ for y in values {{ for z in values {{
                let r = {b}(x, y, z);
                assert_eq!(reduced_{b}(x, y, z), (r < z).then_some(r));
            }} }} }}
        }}
    "#
        ),
    );
    for (from, to) in [
        ("< 17", "<= 17"),
        ("- 17", "- 16"),
        ("u32::MAX", "0"),
        ("17", "0"),
        ("x - 17", "x -% 17"),
    ] {
        let changed = room.replace(from, to);
        assert!(!emit(&changed).1.contains("fn checked_"), "{changed}");
    }
    for (from, to) in [
        ("x == 0", "x == 1"),
        ("||", "&&"),
        ("y != x", "y == x"),
        ("y != x", "y != z"),
        ("z == 0", "z == 1"),
        ("return z", "return x"),
        ("z - 1", "z - 2"),
        ("z - 1", "y - 1"),
    ] {
        let changed = reduce.replace(from, to);
        assert!(!emit(&changed).1.contains("fn reduced_"), "{changed}");
    }
}

#[test]
fn common_byte_prefix_requires_a_unit_step_and_exact_cursor_exits() {
    let source = "pub fn same(x: &[u8], y: &[u8]) -> usize {
        let mut at = 0usize;
        while at < x.len() && at < y.len() decreases x.len() - at {
            if x[at] != y[at] { return at; }
            at += 1;
        }
        at
    }";
    let (name, code) = emit(source);
    let fast = "diff.trailing_zeros()";
    assert!(code.contains(fast));
    assert!(code.contains("u16::from_le_bytes(*a.last_chunk()"));
    assert!(code.contains("u32::from_le_bytes(*a.last_chunk()"));
    assert!(code.contains("u64::from_le_bytes(*a.last_chunk()"));
    assert!(code.contains("u128::from_le_bytes(*a.last_chunk()"));
    assert!(code.contains(&format!("pub fn bounded_{name}(")));
    assert_eq!(code.matches("if diff == 0 { return n; }").count(), 1);
    assert!(code.contains("if n > 48"));
    assert!(code.contains("u128::from_le_bytes(*a[16..].first_chunk()"));
    assert!(code.contains("if a[16..] == b[16..] { return n; }"));
    assert!(code.contains("return 16 + mismatch(&a[16..], &b[16..]);"));
    run(
        "common-byte-prefix",
        &format!(
            r#"
        {code}
        fn main() {{
            let x = [255; 130];
            let mut y = [255; 132];
            // A later mismatch cannot override one in the middle word,
            // including when the two ranges overlap.
            for n in 33..=48 {{
                for i in 16..32 {{
                    let mut z = [255u8; 48];
                    z[i] = 0;
                    z[n - 1] = 1;
                    assert_eq!({name}(&x[1..][..n], &z[..n]), i);
                    assert_eq!(bounded_{name}(&z[..n], &x[1..], i + 1), i);
                }}
            }}
            for n in 1..=128 {{
                let mut z = [0; 128];
                z[..n / 2].fill(255);
                assert_eq!({name}(&x[..n], &z), n / 2);
                assert_eq!({name}(&z, &x[..n]), n / 2);
            }}
            for n in 0..=128 {{
                for m in 0..=128 {{
                    let a = &x[1..][..n];
                    assert_eq!({name}(a, &y[3..][..m]), n.min(m));
                    for cap in [0, n / 2, m, n, usize::MAX] {{
                        assert_eq!(bounded_{name}(a, &y[3..][..m], cap), n.min(m).min(cap));
                    }}
                    for i in 0..n.min(m) {{
                        // Vary the first changed bit as well as the byte.
                        y[3+i] ^= 1 << ((n + i) % 8);
                        assert_eq!({name}(a, &y[3..][..m]), i);
                        assert_eq!({name}(&y[3..][..m], a), i);
                        for cap in [i.saturating_sub(1), i, i + 1, usize::MAX] {{
                            assert_eq!(bounded_{name}(&y[3..][..m], a, cap), i.min(cap));
                        }}
                        y[3+i] = 255;
                    }}
                }}
            }}
        }}
    "#
        ),
    );
    for (from, to) in [
        ("0usize", "1usize"),
        ("&&", "||"),
        ("at < y", "at < x"),
        ("x[at]", "x[0]"),
        ("y[at]", "x[at]"),
        ("!=", "=="),
        ("return at;", "return 0;"),
        ("at += 1", "at += 2"),
        ("\n        at\n", "\n        0usize\n"),
    ] {
        let changed = source.replace(from, to);
        assert_ne!(changed, source);
        let (_, changed_code) = emit(&changed);
        assert!(!changed_code.contains(fast), "{changed}");
        assert!(!changed_code.contains("pub fn bounded_"), "{changed}");
    }
}

#[test]
fn optional_choice_lifts_only_the_unmodified_presence_test() {
    let source = "pub fn pick(flag: u8, x: u64, y: u64) -> u64 { if flag == 0 { return y; } x }";
    let (name, code) = emit(source);
    assert!(code.contains(&format!("pub fn optional_{name}(")));
    run(
        "optional-choice",
        &format!(
            r#"
        {code}
        fn main() {{
            for flag in 0..=u8::MAX {{
                for x in [0, 1, 1 << 63, u64::MAX] {{
                    for y in [0, 1, 1 << 63, u64::MAX] {{
                        let input = (flag != 0).then_some(x);
                        assert_eq!(optional_{name}(input, Some(y)), Some({name}(flag, x, y)));
                        assert_eq!(optional_{name}(input, None), input);
                    }}
                }}
            }}
        }}
    "#
        ),
    );
    for (from, to) in [
        ("==", "!="),
        ("== 0", "== 1"),
        ("return y", "return x"),
        ("} x }", "} y }"),
        ("flag: u8", "flag: u32"),
        ("} x }", "} x +% 1 }"),
        ("return y", "return y +% 1"),
    ] {
        let changed = source.replace(from, to);
        assert_ne!(changed, source);
        assert!(!emit(&changed).1.contains("fn optional_"), "{changed}");
    }
}

#[test]
fn native_predicates_preserve_byte_results_and_operand_order() {
    let mut checks = String::new();
    for op in ["==", "!=", "<", ">", "<=", ">="] {
        let (name, code) = emit(&format!(
            "pub fn compare(a: i8, b: i8) -> u8 {{ if b {op} a {{ 1 }} else {{ 0 }} }}"
        ));
        assert!(code.contains(&format!("pub fn predicate_{name}")));
        checks.push_str(&format!(
            r#"{{
            {code}
            for a in i8::MIN..=i8::MAX {{
                for b in i8::MIN..=i8::MAX {{
                    let test = predicate_{name}(a, b);
                    assert_eq!(test, b {op} a);
                    assert_eq!(test as u8, {name}(a, b));
                }}
            }}
        }}"#
        ));
    }
    let (name, code) = emit("pub fn unit(n: u64) -> u8 { if n == 1 { 1 } else { 0 } }");
    run(
        "native-predicate",
        &format!(
            r#"
        {code}
        fn main() {{
            {checks}
            for n in [0, 1, 2, 1<<63, u64::MAX] {{
                assert_eq!(predicate_{name}(n), n == 1);
                assert_eq!({name}(n), (n == 1) as u8);
            }}
        }}
    "#
        ),
    );
}

#[test]
fn native_predicates_require_a_pure_comparison_and_canonical_tags() {
    for source in [
        "pub fn f(a: u8) -> u8 { if a == 1 { 2 } else { 0 } }",
        "pub fn f(a: u8) -> u8 { if a == 1 { 0 } else { 1 } }",
        "pub fn f(a: u8) -> u8 { if a == 1 { 1 } else { a } }",
        "pub fn f(a: u8) -> u8 { if a +% 1 == 1 { 1 } else { 0 } }",
        "pub fn f(a: u8) -> u16 { if a == 1 { 1 } else { 0 } }",
        "pub fn f(a: u8, x: &mut u8) -> u8 { x = a; if a == 1 { 1 } else { 0 } }",
    ] {
        let (_, code) = emit(source);
        assert!(!code.contains("pub fn predicate_"), "{source}");
    }
}

#[test]
fn guarded_prefix_is_lazy_and_matches_big_endian_words() {
    let mut checks = String::new();
    for (ty, key) in [
        ("u16", "65535"),
        ("u32", "287454020"),
        ("u64", "9223372036854775813"),
    ] {
        let (name, code) = emit(&format!(
            "pub fn query(flag: u8, x: {ty}) -> u8 {{ if flag == 0 || x == {key} {{ 1 }} else {{ 0 }} }}"
        ));
        assert!(code.contains(&format!("pub fn prefix_{name}")));
        checks.push_str(&format!(
            r#"{{
            {code}
            assert!(prefix_{name}(false, || panic!("unused")));
            assert!(!prefix_{name}(true, || None));
            for x in [0, 1, {key}{ty}, {key}{ty} ^ 1, {ty}::MAX] {{
                let mut buf = x.to_be_bytes().to_vec();
                let width = buf.len();
                buf.extend([0, 255]);
                for n in 0..=buf.len() {{
                    let head = if n < width {{ 0 }} else {{ x }};
                    for flag in [false, true] {{
                        let mut calls = 0;
                        let result = prefix_{name}(flag, || {{ calls += 1; Some(&buf[..n]) }});
                        assert_eq!(calls, flag as usize);
                        assert_eq!(result as u8, {name}(flag as u8, head));
                        assert_eq!(result, !flag || (n >= width && x == {key}));
                    }}
                }}
            }}
        }}"#
        ));
    }
    run("guarded-prefix", &format!("fn main() {{ {checks} }}"));
}

#[test]
fn guarded_prefix_only_hints_at_inlining_its_comparison() {
    for (ty, width, key) in [
        ("u16", 2, "12150"),
        ("u32", 4, "287454020"),
        ("u64", 8, "3420028085488415535"),
    ] {
        let (name, code) = emit(&format!(
            "pub fn query(flag: u8, x: {ty}) -> u8 {{ if flag == 0 || x == {key} {{ 1 }} else {{ 0 }} }}"
        ));
        // A call per test costs a loop more than the comparison does.
        let entry = format!(
            "#[inline(always)]
#[allow(dead_code)]
pub fn prefix_{name}<'a>(v0: bool, v1: impl FnOnce() -> Option<&'a [u8]>) -> bool {{
    #[inline]
    fn matches(b: &[u8]) -> bool {{
        b.first_chunk::<{width}>().is_some_and(|h| *h == {key}{ty}.to_be_bytes())
    }}
    !v0 || v1().is_some_and(matches)
}}
"
        );
        assert_eq!(code.matches(&entry).count(), 1, "{code}");
        assert_eq!(code.matches("fn matches(").count(), 1, "{code}");
        assert!(!code.contains("#[inline(never)]"), "{code}");
    }
}

#[test]
fn guarded_prefix_requires_a_leading_byte_flag_and_one_nonzero_word() {
    let source = "pub fn t(f: u8, x: u64) -> u8 { if f == 0 || x == 8 { 1 } else { 0 } }";
    let absent = |source: &str| {
        let (_, code) = emit(source);
        assert!(!code.contains("pub fn prefix_"), "{source}");
        assert!(!code.contains("fn matches("), "{source}");
    };
    assert!(emit(source).1.contains("pub fn prefix_"));
    for (from, to) in [
        ("f: u8", "f: u16"),
        ("f: u8", "f: i8"),
        ("x: u64", "x: u8"),
        ("x: u64", "x: i64"),
        ("x: u64", "x: i32"),
        ("x: u64", "x: &mut u64"),
        ("f: u8", "f: &mut u8"),
        ("f: u8, x: u64", "x: u64, f: u8"),
        ("x: u64)", "x: u64, y: u64)"),
        ("-> u8", "-> u16"),
        ("f == 0", "f != 0"),
        ("f == 0", "f == 1"),
        ("f == 0", "f <= 0"),
        ("||", "&&"),
        ("x == 8", "x == 0"),
        ("x == 8", "x != 8"),
        ("x == 8", "x >= 8"),
        ("x == 8", "x +% 1 == 8"),
        ("x == 8", "x == 8 || x == 9"),
        ("f == 0 || x == 8", "x == 8 || f == 0"),
        ("f == 0 || x == 8", "x == 8"),
        ("f == 0 || x == 8", "(if f == 0 { false } else { x == 8 })"),
        ("{ 1 }", "{ 0 }"),
        ("{ 1 }", "{ 2 }"),
        ("{ 0 }", "{ f }"),
    ] {
        let changed = source.replacen(from, to, 1);
        assert_ne!(changed, source);
        absent(&changed);
    }
    // The same locals as the recognized form, with another value in one arm.
    for test in [
        "if f == 0 { false } else { let t = x == 8; t }",
        "if f == 0 { true } else { let t = x == 8; true }",
        "if f == 0 { true } else { let t = x == 8; f == 1 }",
    ] {
        absent(&source.replace("f == 0 || x == 8", &format!("({test})")));
    }
    // The result must follow the whole test, not the flag alone.
    absent("pub fn t(f: u8, x: u64) -> u8 { let a = f == 0; a || x == 8; if a { 1 } else { 0 } }");
    // The other guarded forms take words, not bytes to compare.
    absent("pub fn t(x: u64, y: u64, f: u8) -> u8 { if f == 1 && x <= y / 2 { 1 } else { 0 } }");
    absent(
        "pub fn t(x: u64, f: u8, y: u64) -> u8 { if x >= 1 && x <= 8 && f == 0 && y != 0 { 1 } else { 0 } }",
    );
}

#[test]
fn guarded_range_preserves_word_bounds_flag_and_nonzero_test() {
    let mut checks = String::new();
    for (ty, lo, hi) in [
        ("u16", 1u64, 4u64),
        ("u32", 27, 27),
        ("u64", 1, 8),
        ("u64", 9, u64::MAX - 1),
    ] {
        let (name, code) = emit(&format!(
            "pub fn fits(x: {ty}, f: u8, y: {ty}) -> u8 {{ if x >= {lo} && x <= {hi} && f == 0 && y != 0 {{ 1 }} else {{ 0 }} }}"
        ));
        assert!(code.contains(&format!("pub fn predicate_{name}")));
        let before = lo.saturating_sub(1);
        let after = hi.saturating_add(1);
        checks.push_str(&format!(
            r#"{{
            {code}
            for x in [0{ty}, {before}, {lo}, {hi}, {after}, {ty}::MAX] {{
                for y in [0{ty}, 1, {ty}::MAX] {{
                    for flag in [false, true] {{
                        let yes = predicate_{name}(x, flag, y);
                        assert_eq!(yes as u8, {name}(x, flag as u8, y));
                        assert_eq!(yes, !flag && x >= {lo} && x <= {hi} && y != 0);
                    }}
                    assert_eq!({name}(x, 255, y), 0);
                }}
            }}
        }}"#
        ));
    }
    run("guarded-range", &format!("fn main() {{ {checks} }}"));
}

#[test]
fn guarded_range_requires_a_closed_interval_and_the_exact_flag_tests() {
    let source = "pub fn ok(x: u64, f: u8, y: u64) -> u8 { if x >= 2 && x <= 7 && f == 0 && y != 0 { 1 } else { 0 } }";
    for (a, b) in [
        ("x >=", "y >="),
        (">=", ">"),
        ("x <=", "y <="),
        ("<=", "<"),
        (">= 2", ">= 8"),
        ("== 0", "== 1"),
        ("!= 0", "!= 2"),
        ("y !=", "x !="),
        ("&& f", "|| f"),
        ("&& y", "|| y"),
        ("{ 1 }", "{ 2 }"),
        ("{ 0 }", "{ f }"),
        ("u64", "i64"),
        ("y: u64", "y: u32"),
    ] {
        let (_, code) = emit(&source.replace(a, b));
        assert!(!code.contains("pub fn predicate_"), "{a} -> {b}");
    }
}

#[test]
fn guarded_quotient_agrees_at_word_limits() {
    let mut checks = String::new();
    for (ty, d) in [("u16", 3), ("u32", 5), ("u64", 2)] {
        let (name, code) = emit(&format!(
            "pub fn fits(x: {ty}, y: {ty}, flag: u8) -> u8 {{ if flag == 1 && x <= y / {d} {{ 1 }} else {{ 0 }} }}"
        ));
        assert!(code.contains(&format!("pub fn predicate_{name}")));
        checks.push_str(&format!(
            r#"{{
            {code}
            for y in (0..=256{ty}).chain([{ty}::MAX - 1, {ty}::MAX]) {{
                for x in [0, y / {d}, y / {d} + 1, {ty}::MAX] {{
                    for flag in [false, true] {{
                        let result = predicate_{name}(x, y, flag);
                        assert_eq!(result as u8, {name}(x, y, flag as u8));
                        assert_eq!(result, flag && (x as u128) * {d} <= y as u128);
                    }}
                }}
            }}
        }}"#
        ));
    }
    run("guarded-quotient", &format!("fn main() {{ {checks} }}"));
}

#[test]
fn guarded_predicates_check_both_short_circuit_arms_and_byte_results() {
    for test in [
        "f == 1 || x == 8",
        "f == 0 || x == 0",
        "f == 0 && x == 8",
        "f == 0 || x != 8",
        "f == 0 || x == 8 && f == 1",
    ] {
        let (_, code) = emit(&format!(
            "pub fn test(f: u8, x: u64) -> u8 {{ if {test} {{ 1 }} else {{ 0 }} }}"
        ));
        assert!(!code.contains("pub fn prefix_"), "{test}");
    }
    let source =
        "pub fn q(x: u64, y: u64, f: u8) -> u8 { if f == 1 && x <= y / 2 { 1 } else { 0 } }";
    for (a, b) in [
        ("f == 1", "f != 1"),
        ("&&", "||"),
        ("x <=", "y <="),
        ("<=", "<"),
        ("y /", "x /"),
        ("{ 1 }", "{ 2 }"),
        ("{ 0 }", "{ f }"),
        ("u64", "i64"),
    ] {
        let (_, code) = emit(&source.replace(a, b));
        assert!(!code.contains("pub fn predicate_"), "{a} -> {b}");
    }
}
