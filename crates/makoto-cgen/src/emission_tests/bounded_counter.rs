use super::{program, rust_inline::run};
use crate::{emit_library_bundle, target::Target, Mode};

const COUNTER: &str = r#"
pub fn update(x: u8, item: u8, target: u8, cap: u8, out: &mut u8) -> u8 {
    if item != target || x >= cap {
        out = x;
        return 0;
    }
    out = x + 1;
    if out == cap { 1 } else { 0 }
}
fn main() {}
"#;

fn emit(source: &str) -> (String, String) {
    let p = program(source);
    let modules = ["main".into()].into();
    let bundle = |mode| emit_library_bundle(&p, mode, &modules, Target::Portable).unwrap();
    assert!(bundle(Mode::Checked).rust_inline.is_empty());
    bundle(Mode::Release).rust_inline.pop_first().unwrap()
}

#[test]
fn checked_slots_agree_with_total_increments() {
    let mut checks = String::new();
    for (word, limit) in [
        ("u8", 1u64),
        ("u8", 255),
        ("u16", 13),
        ("u32", 1024),
        ("u64", 8),
        ("u64", u64::MAX),
    ] {
        let (name, code) = emit(&format!(
            "pub fn next(i: {word}) -> {word} {{ if i >= {limit} {{ return i; }} i + 1 }} fn main() {{}}"
        ));
        assert!(code.contains(&format!("pub mod slot_{name}")));
        checks.push_str(&format!(
            r#"{{
            {code}
            use slot_{name}::Slot;
            for i in (0..=255{word}).chain([{limit}{word}-1, {limit}, {word}::MAX]) {{
                assert_eq!({name}(i), if i < {limit} {{ i+1 }} else {{ i }});
                let slot = Slot::new(i);
                assert_eq!(slot.is_some(), i < {limit});
                if let Some(s) = slot {{
                    assert_eq!(s.index(), i);
                    assert_eq!(s.advance(), {name}(i));
                }}
            }}
        }}"#
        ));
    }
    run("checked-slots", &format!("fn main() {{ {checks} }}"));
}

#[test]
fn checked_slots_require_the_literal_guard_and_both_exact_returns() {
    let source = "pub fn next(i: u64) -> u64 { if i >= 8 { return i; } i + 1 } fn main() {}";
    for (from, to) in [
        (">=", ">"),
        (">=", "<"),
        ("8", "0"),
        ("return i;", "return 0;"),
        ("i + 1", "i + 2"),
        ("i + 1", "i +% 1"),
        ("i + 1", "1 + i"),
        ("u64", "i64"),
        ("i: u64", "i: u64, extra: u64"),
    ] {
        let changed = source.replace(from, to);
        let (_, code) = emit(&changed);
        assert!(!code.contains("pub mod slot_"), "{changed}");
    }
}

#[test]
fn bounded_counter_preserves_each_transition_and_rejects_inactive_starts() {
    let (name, code) = emit(COUNTER);
    assert!(code.contains("pub mod active_"), "{code}");
    run(
        "bounded-counter",
        &format!(
            r#"
        {code}
        use active_{name}::Counter;
        fn main() {{
            for limit in 0..=u8::MAX {{
                for count in 0..=u8::MAX {{
                    let state = Counter::new(count, limit);
                    assert_eq!(state.is_some(), count < limit);
                    for item in [0, 1, 255] {{
                        let mut out = !count;
                        let stop = {name}(count, item, 1, limit, &mut out);
                        let hit = count < limit && item == 1;
                        assert_eq!(out, count + hit as u8);
                        assert_eq!(stop, (hit && out == limit) as u8);
                        if let Some(active) = state {{
                            let (n, next) = active.step(item, 1);
                            assert_eq!(n, out);
                            assert_eq!(next.map(Counter::bounds), (stop == 0).then_some((out, limit)));
                        }}
                    }}
                }}
            }}
            let mut active = Counter::new(0, 255).unwrap();
            for i in 1..=255 {{
                let (n, next) = active.step(i, i);
                assert_eq!(n, i);
                if i == 255 {{ assert!(next.is_none()); }} else {{ active = next.unwrap(); }}
            }}
        }}
    "#
        ),
    );
}

#[test]
fn bounded_counter_requires_exact_guard_write_and_stop_result() {
    for (from, to) in [
        ("item != target", "item == target"),
        ("item != target", "item != cap"),
        ("||", "&&"),
        ("x >= cap", "x > cap"),
        ("x >= cap", "x >= target"),
        ("out = x;", "out = target;"),
        ("return 0;", "return 1;"),
        ("x + 1", "x + 2"),
        ("x + 1", "x +% 1"),
        ("out == cap", "x == cap"),
        ("out == cap", "out != cap"),
        ("{ 1 } else", "{ 2 } else"),
        ("else { 0 }", "else { 1 }"),
    ] {
        let source = COUNTER.replace(from, to);
        assert_ne!(source, COUNTER);
        let (_, code) = emit(&source);
        assert!(!code.contains("pub mod active_"), "{source}");
    }
}
