//! Keep the two arms' binary operands independent of a second result
//! field and the predicate input. Moving a read across the first effect
//! of the second arm is speculative, even when the write stays in place.
use super::super::continuations::snapshot_field;
use super::super::{exit, Block, ExprKind, Source, StmtKind};
use super::{branch, capture, capture_named, join_point, payload, At, Write};

pub(in super::super) enum Pass {
    Independent,
    Crossed,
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
    let input = snapshot_field(src, &g.cond);
    let miss = src.tail(b);
    let fail = format!("{store}{miss}");
    let tested = format!("let learn_test = {cond};\n");
    let finish = |condition, result: &str| {
        let success = format!("return {result};\n");
        Write::AfterTest.finish(condition, &store, &success, &miss)
    };

    for early in [1, 0] {
        for on_hit in [true, false] {
            // The first arm can compute the expression on success
            // before writing, or capture both operands and use them
            // after writing. Always rewrite spans in source order.
            let mut steps = [[if on_hit { Return } else { After }, Before]; 2];
            steps[early] = [Match, Return];
            let operands = [(lhs.as_ref(), steps[0]), (rhs.as_ref(), steps[1])];
            let pair = capture(src, hit, &operands);
            let save = &pair.shared;
            let load = &pair.after[0];
            let fill = &pair.before[1];
            let first = |before: &str, after: &str, success: &str, result: &str| {
                let yes = format!("{success}{store}return {result};\n");
                let exit = branch(cond, &yes, &fail);
                format!("{read}{before}{call}{load}{after}{exit}")
            };
            let (calc, result) = if on_hit {
                let expr = capture(src, field, &operands);
                let ready = capture_named(src, hit, &[(field, [After, Return])], "learn_arg");
                (
                    format!("let learn_arg0 = {};\n", expr.result[0]),
                    ready.result,
                )
            } else {
                (String::new(), pair.result.clone())
            };
            let left = first("", "", &calc, &result[0]);
            let done = finish(cond, &pair.result[1]);
            let mut split = |family, left: &str, pre: &str, mid: &str, right: &str| {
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

            // Save the second arm's operand either after or before
            // its first statement. Stage the other field separately.
            let (pre, mid) = if on_hit {
                ("", fill.as_str())
            } else {
                (fill.as_str(), "")
            };
            let both = capture(src, hit, &[operands[0], operands[1], (extra, [After; 2])]);
            let second = &both.after[1];
            let success = format!("return {};\n", both.result[1]);
            let ready = branch("learn_test", &success, &miss);
            let with_field = format!("{read}{call}{second}{tested}{store}{ready}");
            let after_test = format!("{read}{call}{tested}{second}{store}{ready}");
            if matches!(pass, Pass::Crossed) {
                // Change the operand's position independently of the
                // cached exit. Keep the extra read near the predicate.
                for right in [&with_field, &after_test] {
                    split("cross-field", &left, mid, pre, right);
                }
                // Independently move the first arm's binary operation
                // across the store. Its operand reads still follow the
                // selected schedule, so the value may become stale.
                let alternate = if on_hit {
                    first("", "", "", &pair.result[0])
                } else {
                    let expr = capture(src, field, &operands);
                    let saved = capture_named(src, hit, &[(field, [After, Return])], "learn_arg");
                    let calc = format!("let learn_arg0 = {};\n", expr.result[0]);
                    first("", "", &calc, &saved.result[0])
                };
                for (a, z) in [(pre, mid), (mid, pre)] {
                    split("cross-result", &alternate, a, z, &with_field);
                }
                continue;
            }
            let mut stage = |family, value: &str, tail: &str| {
                let right = format!("{read}{call}{tail}");
                split(family, &left, &format!("{pre}{value}"), mid, &right);
                split(family, &left, pre, &format!("{mid}{value}"), &right);
                split(
                    family,
                    &left,
                    pre,
                    mid,
                    &format!("{read}{call}{value}{tail}"),
                );
            };
            stage("fill-field", second, &finish(cond, &both.result[1]));
            if let Some((copy, guard)) = &input {
                stage("fill-predicate", copy, &finish(guard, &pair.result[1]));
            }
            split("fill-field", &left, pre, mid, &after_test);

            // Split the predicate input and the remaining field across
            // the first effect. Neither may use the other arm's copy.
            if let Some((copy, guard)) = &input {
                let right = format!("{read}{call}{}", finish(guard, &both.result[1]));
                for (a, z) in [(copy, second), (second, copy)] {
                    split(
                        "fill-pair",
                        &left,
                        &format!("{pre}{a}"),
                        &format!("{mid}{z}"),
                        &right,
                    );
                }
            }

            // Keep the entire second path fixed while shortening or
            // extending the lifetime of the extra field on the first.
            let (value, result) = if on_hit {
                let saved = capture_named(
                    src,
                    hit,
                    &[(field, [After, Return]), (extra, [Before, Return])],
                    "learn_arg",
                );
                (saved.before, saved.result)
            } else {
                let saved = capture(
                    src,
                    hit,
                    &[operands[0], operands[1], (extra, [Before, Return])],
                );
                (saved.before, saved.result)
            };
            let value = value[0].as_str();
            let right = format!("{read}{call}{done}");
            for (before, after, inside) in [(value, "", ""), ("", value, ""), ("", "", value)] {
                let arm = first(before, after, &format!("{inside}{calc}"), &result[0]);
                split("hit-field", &arm, pre, mid, &right);
            }
        }
    }
}

#[test]
fn a_saved_predicate_and_a_saved_return_field_can_go_stale_independently() {
    let src = r#"
        #[derive(Copy)]
        struct State { n: u8, a: u8, b: u8, limit: u8, tag: u8, saved: Option<u8> }
        #[derive(Copy)]
        enum Event { Idle, Hit(u8, u8, u8) }
        fn produce(s: &State, key: u8, n: u8) -> u8 { key ^ n }
        fn test(v: u8, limit: &u8) -> bool { v == limit }
        fn exact(s: &mut State) -> Event {
            if s.n == 8 { return Event::Idle; }
            let k = match s.saved {
                Some(v) => v,
                None => { s.saved = Some(2u8); 2u8 }
            };
            let n = s.n;
            let out = produce(&s, k, n);
            s.n = n +% 1;
            if test(out, &s.limit) { return Event::Hit(out, s.a -% s.b, s.tag); }
            Event::Idle
        }
        fn preview(t: &mut State) -> Event { 99 }
        fn main() {}
    "#;
    let check = super::super::tests::check_schedules;
    let plain = check(src);
    let guard = check(&src.replace("s.saved =", "s.limit = 6; s.saved ="));
    let written = check(&src.replace("s.n = n", "s.tag = n"));
    for family in [
        "fill-field",
        "fill-predicate",
        "fill-pair",
        "hit-field",
        "cross-field",
        "cross-result",
    ] {
        assert!(plain.contains(&(family, true)), "{family}");
        assert!(!plain.contains(&(family, false)), "{family}");
        // Only reads of the predicate input before the arm effect go stale.
        assert!(guard.contains(&(family, true)), "{family}");
        assert_eq!(
            guard.contains(&(family, false)),
            matches!(family, "fill-predicate" | "fill-pair"),
            "{family}"
        );
        // The final assignment invalidates every early copy of the tag.
        assert_eq!(
            written.contains(&(family, true)),
            family == "fill-predicate",
            "{family}"
        );
        assert_eq!(
            written.contains(&(family, false)),
            family != "fill-predicate",
            "{family}"
        );
    }
}
