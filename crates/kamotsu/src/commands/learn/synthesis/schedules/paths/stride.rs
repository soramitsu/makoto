//! Schedule an operand and a second result field on both match arms.
//! A read before the match cannot stand in for a new read after an
//! effect, even if the two arms happen to choose the same projection.
use super::super::{exit, Block, ExprKind, Source, StmtKind};
use super::{branch, capture, capture_named, join_point, payload, At};

pub(in super::super) enum Pass {
    Separate,
    Placement,
}

pub(in super::super) fn propose(
    src: &Source<'_>,
    b: &Block,
    pass: Pass,
    add: &mut impl FnMut(&'static str, String),
) {
    use At::*;
    let [prefix @ .., produce, write, test] = b.stmts.as_slice() else {
        return;
    };
    let (StmtKind::Let(out), StmtKind::Assign(_), Some(g), Some(_)) =
        (&produce.kind, &write.kind, exit(test), &b.tail)
    else {
        return;
    };
    if !matches!(out.init.kind, ExprKind::Call(_)) {
        return;
    }
    let Some((base, choice, read, _)) = join_point(src, prefix, out) else {
        return;
    };
    let Some((hit, fields)) = payload::fields(g, &out.name.name) else {
        return;
    };
    let [field, extra] = fields.as_slice() else {
        return;
    };
    let ExprKind::Binary { lhs, rhs, .. } = &field.kind else {
        return;
    };
    let head = src.lines(base);
    let call = src.lines(std::slice::from_ref(produce));
    let store = src.lines(std::slice::from_ref(write));
    let cond = src.text(g.cond.span);
    let miss = src.tail(b);
    let fail = format!("{store}{miss}");
    let tested = format!("let learn_test = {cond};\n");
    let ret = |result: &str| format!("return {result};\n");
    let before_write =
        |value: &str, result: &str| branch(cond, &format!("{value}{store}{}", ret(result)), &fail);

    for early in [1, 0] {
        for on_hit in [true, false] {
            for local in [1, 0] {
                if matches!(pass, Pass::Placement) && early == local {
                    continue;
                }
                // Capture rewrites disjoint spans in source order. A
                // second copy of the shared operand gets its own name.
                let mut points = [[if on_hit { Return } else { After }, Return]; 2];
                points[early][0] = Match;
                points[local][1] = Before;
                let operands = [(lhs.as_ref(), points[0]), (rhs.as_ref(), points[1])];
                let pair = capture(src, hit, &operands);
                let save = &pair.shared;
                let fill = &pair.before[1];
                let expr = capture(src, field, &operands);
                let calc = |arm: usize| format!("let learn_arg0 = {};\n", expr.result[arm]);
                let result = capture_named(src, hit, &[(field, [After; 2])], "learn_arg");
                let first = format!("{read}{call}{}", pair.after[0]);
                let (combine, value) = if on_hit {
                    (calc(0), &result.result[0])
                } else {
                    (String::new(), &pair.result[0])
                };
                let left = first.clone() + &before_write(&combine, value);

                let mut emit =
                    |family, save: &str, left: &str, pre: &str, mid: &str, right: &str| {
                        let Some(fork) = src.scheduled_arms(
                            choice,
                            [Some(left), Some(right)],
                            false,
                            ["", pre],
                            Some((1, 1, mid)),
                        ) else {
                            return;
                        };
                        let body = format!("{save}{fork}\n");
                        add(family, format!("{head}{body}"));
                        if let Some((last, prior)) = base.split_last() {
                            if let Some(guard) = exit(last) {
                                add(family, src.lines(prior) + &src.inverted(guard, &body));
                            }
                        }
                    };

                let both = capture(
                    src,
                    hit,
                    &[operands[0], operands[1], (extra, [Before, After])],
                );
                let load = &both.after[1];
                let finish = branch("learn_test", &ret(&both.result[1]), &miss);
                let tail = format!("{call}{load}{tested}{store}{finish}");
                let right = format!("{read}{tail}");

                // Keep the other field and the binary calculation in
                // separate slots. Only the field is needed before the
                // conditional when the result is built on success.
                let named = capture_named(
                    src,
                    hit,
                    &[(field, [After; 2]), (extra, [Before; 2])],
                    "learn_arg",
                );
                if matches!(pass, Pass::Placement) {
                    // Try shortening the first operand's lifetime to one
                    // arm, then extending it across both. Reusing it
                    // across effects requires the full-state proof.
                    let mut shared = operands;
                    shared[early].1[1] = Match;
                    let together =
                        capture(src, hit, &[shared[0], shared[1], (extra, [Return, After])]);
                    let end = branch("learn_test", &ret(&together.result[1]), &miss);
                    let shared_right = format!("{read}{call}{load}{tested}{store}{end}");
                    let local_left = format!("{save}{left}");
                    for (pre, mid) in [(fill.as_str(), ""), ("", fill.as_str())] {
                        emit("arm-field", "", &local_left, pre, mid, &right);
                        emit("shared-field", save, &left, pre, mid, &shared_right);
                    }
                    // Form the second arm's result on either side of its
                    // predicate, keeping the write and extra read fixed.
                    let result = calc(1);
                    let end = branch("learn_test", &ret(&named.result[1]), &miss);
                    for steps in [format!("{result}{tested}"), format!("{tested}{result}")] {
                        let arm = format!("{read}{call}{}{steps}{store}{end}", named.before[1]);
                        emit("field-result", save, &left, "", fill, &arm);
                    }
                    continue;
                }

                let mut split = |family, left: &str, pre: &str, mid: &str, right: &str| {
                    emit(family, save, left, pre, mid, right);
                };
                if early == local {
                    // Independently cross the first effect and the
                    // predicate. The other operand stays late.
                    let after = format!("{read}{call}{tested}{load}{store}{finish}");
                    for arm in [&right, &after] {
                        split("repeat-operand", &left, fill, "", arm);
                        split("repeat-operand", &left, "", fill, arm);
                    }
                }

                // Hold the second path fixed. Try loading the extra
                // field on the first path only after success, or just
                // after the producer, preserving the calculation site.
                let saved = if on_hit { &named } else { &both };
                let copy = &saved.before[0];
                for (after, inside) in [(copy.as_str(), ""), ("", copy.as_str())] {
                    let end = before_write(&format!("{inside}{combine}"), &saved.result[0]);
                    split(
                        "both-fields",
                        &format!("{first}{after}{end}"),
                        "",
                        fill,
                        &right,
                    );
                }

                // Conversely keep the first arm fixed while making one
                // of the second arm's reads or calculations hit-only.
                let end = before_write(load, &both.result[1]);
                split(
                    "fill-success",
                    &left,
                    "",
                    fill,
                    &format!("{read}{call}{end}"),
                );
                let end = before_write(&calc(1), &named.result[1]);
                let success = format!("{read}{call}{}{end}", named.before[1]);
                split("fill-success", &left, "", fill, &success);

                // The intervening scalar read can cross the preamble
                // independently of the operand. The proof must still
                // check the producer's inputs and the final update.
                if !read.is_empty() {
                    split("fill-scalar", &left, &read, fill, &tail);
                    split("fill-scalar", &left, "", &format!("{fill}{read}"), &tail);
                }
            }
        }
    }
}

#[test]
fn arm_local_reads_must_observe_their_own_effects() {
    let src = r#"
        #[derive(Copy)]
        struct State { n: u8, a: u8, b: u8, tag: u8, saved: Option<u8> }
        #[derive(Copy)]
        enum Event { Idle, Hit(u8, u8, u8) }
        fn produce(s: &State, k: u8, n: u8) -> u8 { k ^ n }
        fn test(v: u8) -> bool { v == 0 }
        fn exact(s: &mut State) -> Event {
            if s.n == 8 { return Event::Idle; }
            let k = match s.saved {
                Some(v) => v,
                None => { s.saved = Some(2u8); 2u8 }
            };
            let n = s.n;
            let out = produce(&s, k, n);
            s.n = n +% 1;
            if test(out) { return Event::Hit(out, s.a -% s.b, s.tag); }
            Event::Idle
        }
        fn preview(t: &mut State) -> Event { 99 }
        fn main() {}
    "#;
    // Equivalence alone would also accept an unused eager calculation.
    // Verify that the success-only variant actually delays the work.
    use makoto_base::FileId;
    use makoto_syntax::{ast::ItemKind, parse_file, FileRole};
    let ast = parse_file(FileId(0), FileRole::Impl, src).0;
    let body = ast
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Fn(f) if f.name.name == "exact" => f.body.as_ref(),
            _ => None,
        })
        .unwrap();
    let mut delayed = false;
    propose(&Source(src), body, Pass::Separate, &mut |family, text| {
        if family == "fill-success" {
            let arm = text.split_once("None =>").unwrap().1;
            let (before, after) = arm.split_once("if test(out)").unwrap();
            assert!(!before.contains("let learn_arg0"));
            delayed |= after.contains("let learn_arg0");
        }
    });
    assert!(delayed);

    let check = super::super::tests::check_schedules;
    let plain = check(src);
    let changed = check(&src.replace("s.saved =", "s.a = 6; s.saved ="));
    let moved = check(&src.replace("s.saved =", "s.n = 7; s.saved ="));
    let written = check(&src.replace("s.n = n", "s.tag = n"));
    for family in [
        "repeat-operand",
        "both-fields",
        "fill-success",
        "fill-scalar",
        "arm-field",
        "shared-field",
        "field-result",
    ] {
        // Subtraction exposes any reversal when the right operand is early.
        assert!(plain.contains(&(family, true)), "{family}");
        assert!(!plain.contains(&(family, false)), "{family}");
        // Either a preamble read or reuse of a pre-match binding can
        // be stale. A separate read after the effect is still valid.
        assert!(changed.contains(&(family, true)), "{family}");
        assert_eq!(
            changed.contains(&(family, false)),
            matches!(family, "repeat-operand" | "arm-field" | "shared-field"),
            "{family}"
        );
        assert!(moved.contains(&(family, true)), "{family}");
        assert_eq!(
            moved.contains(&(family, false)),
            family == "fill-scalar",
            "{family}"
        );
        // Even a hit-only copy before the final write is too early here.
        assert!(written.contains(&(family, false)), "{family}");
        assert!(!written.contains(&(family, true)), "{family}");
    }
}
