use super::{function, implementation, program};
use crate::{Mode, emit_c, range_checks};
use makoto_core::{Program, StmtKind};

fn range_plan(p: &Program, name: &str) -> Option<range_checks::RangeChecks> {
    let f = p.func(function(p, name));
    let found = f
        .body
        .as_ref()
        .unwrap()
        .iter()
        .find_map(|stmt| match &stmt.kind {
            StmtKind::While {
                head, cond, body, ..
            } => Some((head, cond, body)),
            _ => None,
        })
        .unwrap();
    range_checks::analyze(f, found.0, found.1, found.2)
}

#[test]
fn remaining_window_bounds_guard_proves_only_the_offsets_within_its_stride() {
    const SOURCE: &str = r#"
        fn fold(bytes: &[u8], start: usize, limit: usize) -> u64 {
            let mut pos = start;
            let mut sum = 1u64;
            while limit - pos >= 4 decreases limit - pos {
                let first = bytes[pos];
                let last = bytes[pos + OFFSET];
                sum = (sum *% 17) +% (first as u64) +% (last as u64);
                if first == 255 { return sum; }
                pos += STEP;
            }
            sum
        }
        fn main() {}
    "#;
    let source = SOURCE.replace("OFFSET", "3").replace("STEP", "4");
    let p = program(&source);
    let inside = range_plan(&p, "fold").unwrap();
    assert_eq!(inside.guard.as_deref(), Some("v3 <= v2 && v2 <= v0->len"));
    let c = emit_c(&p, Mode::Checked).unwrap();
    let emitted = implementation(&c, &p, "fold");
    let (fast, original) = emitted.split_once("\n    else {").unwrap();
    assert!(!fast.contains("mk_checked_fault("));
    assert!(original.lines().any(|line| line.ends_with(", 101);")));
    assert!(original.lines().any(|line| line.ends_with(", 102);")));

    let beyond = program(&source.replace("bytes[pos + 3]", "bytes[pos + 4]"));
    let outside = range_plan(&beyond, "fold").unwrap();
    assert_eq!(inside.sites.len(), outside.sites.len());
    assert!(
        outside
            .guard
            .unwrap()
            .contains("v2 <= v0->len - UINT64_C(4)")
    );
    for changed in [
        source.replace("pos += 4", "pos += 3"),
        source.replace("return sum;", "pos += 4;"),
    ] {
        assert!(range_plan(&program(&changed), "fold").is_none());
    }
}

#[test]
fn descending_reductions_bind_the_initial_cursor_and_reject_cursor_rewrites() {
    const SOURCE: &str = r#"
        fn reverse(bytes: &[u8], low: usize, high: usize) -> u64 {
            let mut pos = high;
            let mut sum = 1u64;
            while pos > low decreases pos - low {
                pos -= 1;
                sum = sum *% 3 +% (bytes[pos] as u64);
            }
            sum
        }
        fn main() {}
    "#;
    let p = program(SOURCE);
    let reversed = range_plan(&p, "reverse").unwrap();
    assert_eq!(reversed.guard.as_deref(), Some("v3 <= v0->len"));
    assert_eq!(reversed.sites.len(), 2);
    let c = emit_c(&p, Mode::Checked).unwrap();
    let body = implementation(&c, &p, "reverse");
    assert!(!body.contains("&& mk_bulk_"));
    let (fast, fallback) = body.split_once("\n    else {").unwrap();
    assert!(!fast.contains("mk_checked_fault("));
    assert!(fallback.lines().any(|line| line.ends_with(", 101);")));
    for changed in [
        SOURCE.replace("pos -= 1;", "pos -= 2;"),
        SOURCE.replace("pos -= 1;", "pos -= 1; pos = low;"),
    ] {
        assert!(range_plan(&program(&changed), "reverse").is_none());
    }
}

#[test]
fn column_loop_with_a_call_and_early_return_hoists_only_stable_bounds() {
    const SOURCE: &str = r#"
        fn add(total: &mut usize, x: u8, y: u8) -> bool {
            total += x as usize;
            x == y
        }
        fn batch(left: &[u8], right: &[u8], until: usize) -> usize {
            let mut i = 0usize;
            let mut total = 0usize;
            while i < until decreases until - i {
                let x = left[i];
                let y = right[i];
                let ok = add(&mut total, x, y);
                if !ok { return total; }
                i += 1;
            }
            total
        }
        fn main() {}
    "#;
    let p = program(SOURCE);
    let plan = range_plan(&p, "batch").unwrap();
    assert_eq!(
        plan.guard.as_deref(),
        Some("v2 <= v0->len && v2 <= v1->len")
    );
    assert_eq!(plan.sites.len(), 3); // Both subscripts and the final increment.
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit_c(&p, mode).unwrap();
        let body = implementation(&c, &p, "batch");
        let (fast, fallback) = body.split_once("\n    else {").unwrap();
        for path in [fast, fallback] {
            assert_eq!(
                path.matches(&format!("mk_fn{}(", function(&p, "add").0))
                    .count(),
                1
            );
        }
        assert!(!fast.contains("mk_checked_fault(") && !fast.contains(" % "));
        if mode == Mode::Checked {
            assert_eq!(fallback.matches(", 101);").count(), 2);
            assert!(fallback.contains(", 102);"));
        } else {
            assert_eq!(fallback.matches(" % ").count(), 2);
        }
    }

    // The final increment and later reads would use the cursor after the call.
    let mutated = program(&SOURCE.replace("add(&mut total", "add(&mut i"));
    assert!(range_plan(&mutated, "batch").is_none());
}

#[test]
fn calls_inside_a_failure_arm_keep_only_the_loop_head_bound() {
    const SOURCE: &str = r#"
        fn replace(slot: &mut usize, value: usize) { slot = value; }
        fn batch(tags: &[u8], amounts: &[u8], end: usize, next: usize) -> usize {
            let mut i = 0usize;
            let mut sum = 0usize;
            while i < end decreases end - i {
                let tag = tags[i];
                if tag == 0 {
                    let mut slot = i + 1;
                    replace(&mut slot, next);
                    replace(&mut sum, amounts[i] as usize);
                    return sum +% (amounts[slot] as usize);
                }
                i += 1;
            }
            sum
        }
        fn main() {}
    "#;
    let p = program(SOURCE);
    let plan = range_plan(&p, "batch").unwrap();
    assert_eq!(
        plan.guard.as_deref(),
        Some("v2 <= v0->len && v2 <= v1->len")
    );
    assert_eq!(plan.sites.len(), 3); // tags[i], amounts[i], and the increment.
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit_c(&p, mode).unwrap();
        let body = implementation(&c, &p, "batch");
        let (fast, fallback) = body.split_once("\n    else {").unwrap();
        let check = if mode == Mode::Checked {
            ", 101);"
        } else {
            " % "
        };
        // next is arbitrary. The use of slot still needs a check on both paths.
        assert_eq!(fast.matches(check).count(), 1);
        assert_eq!(fallback.matches(check).count(), 3);
        for path in [fast, fallback] {
            assert_eq!(
                path.matches(&format!("mk_fn{}(", function(&p, "replace").0))
                    .count(),
                2
            );
        }
    }

    for changed in [
        SOURCE.replace("replace(&mut slot,", "replace(&mut i,"),
        SOURCE.replace(
            "replace(&mut slot, next);",
            "if next == 0 { replace(&mut slot, next); }",
        ),
        SOURCE.replace(
            "replace(&mut slot, next);",
            &"replace(&mut slot, next);".repeat(81),
        ),
    ] {
        assert!(range_plan(&program(&changed), "batch").is_none());
    }
}
