//! Interleave the first arm's predicate and update with its result reads.
//! The second arm keeps its own operand on either side of its first effect.
//! Captures are speculative. A changed predicate, result or final value
//! must still be rejected by the full-state checker.
use super::super::continuations::snapshot_field;
use super::super::{block, exit, Block, ExprKind, Source, StmtKind};
use super::{branch, capture, capture_named, join_point, payload, At, Write};
use makoto_syntax::ast::AssignOp;

pub(in super::super) enum Pass {
    Interleave,
    Defer,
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
    let (StmtKind::Let(out), StmtKind::Assign(update), Some(g), Some(_)) =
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
    let tested = format!("let learn_test = {cond};\n");
    let input = snapshot_field(src, &g.cond);
    let miss = src.tail(b);
    let fail = format!("{store}{miss}");
    let ret = |value: &str| format!("return {value};\n");
    let pending = (update.op == AssignOp::Assign
        && matches!(update.value.kind, ExprKind::Binary { .. }))
    .then(|| {
        (
            format!("let learn_next = {};\n", src.text(update.value.span)),
            format!("{} = learn_next;\n", src.text(update.place.span)),
        )
    });

    for early in [0, 1] {
        // The extra field gets a separate slot from the late operand.
        // The slot names do not constrain the actual order of evaluation.
        let mut points = [[After, Before]; 2];
        points[early] = [Match, Return];
        let operands = |p: [[At; 2]; 2]| [(lhs.as_ref(), p[0]), (rhs.as_ref(), p[1])];
        let [a, b] = operands(points);
        let pair = capture(src, hit, &[a, b, (extra, [Before, After])]);
        let save = &pair.shared;
        let other = &pair.after[0];
        let tag = &pair.before[0];
        let fill = &pair.before[1];
        let yes = ret(&pair.result[0]);
        let second = Write::AfterTest.finish(cond, &store, &ret(&pair.result[1]), &miss);
        let right = format!("{read}{call}{}{second}", pair.after[1]);
        let mut schedule = |family, left: &str, right: &str| {
            for (pre, mid) in [(fill.as_str(), ""), ("", fill.as_str())] {
                let Some(fork) = src.scheduled_arms(
                    choice,
                    [Some(left), Some(right)],
                    false,
                    ["", pre],
                    Some((1, 1, mid)),
                ) else {
                    continue;
                };
                let body = format!("{save}{fork}\n");
                add(family, format!("{head}{body}"));
                if let Some((last, prior)) = base.split_last() {
                    if let Some(guard) = exit(last) {
                        add(family, src.lines(prior) + &src.inverted(guard, &body));
                    }
                }
            }
        };

        if matches!(pass, Pass::Defer) {
            // Keep the other arm unchanged. Instead of retaining the extra
            // result field across the test, retain the input or pending
            // value. The field is read at the original return site.
            let late = capture(src, hit, &[a, b]);
            let first_result = ret(&late.result[0]);
            let second_result = ret(&late.result[1]);
            let first = Write::InBranches.finish(cond, &store, &yes, &miss);
            let left = format!("{read}{call}{other}{tag}{first}");
            points[1 - early][0] = Return;
            let expr = capture(src, field, &operands(points));
            let computed = capture_named(src, hit, &[(field, [After, Return])], "learn_arg");
            let calc = format!("let learn_arg0 = {};\n", expr.result[0]);
            let success = ret(&computed.result[0]);
            let mut defer = |family, saved: &str, guard: &str, commit: &str| {
                let end = Write::InBranches.finish(guard, commit, &first_result, &miss);
                for order in [
                    format!("{saved}{call}{other}"),
                    format!("{call}{saved}{other}"),
                    format!("{call}{other}{saved}"),
                ] {
                    schedule(family, &format!("{read}{order}{end}"), &right);
                }
                // Alternatively compute the binary expression only on
                // success. Read the late operand before committing.
                let on_hit = branch(
                    guard,
                    &format!("{calc}{commit}{success}"),
                    &format!("{commit}{miss}"),
                );
                let second = Write::AfterTest.finish(guard, commit, &second_result, &miss);
                for order in [format!("{saved}{call}"), format!("{call}{saved}")] {
                    schedule("defer-hit", &format!("{read}{order}{on_hit}"), &right);
                    schedule("defer-fill", &left, &format!("{read}{order}{second}"));
                }
            };
            if let Some((copy, guard)) = &input {
                defer("defer-input", copy, guard, &store);
            }
            if let Some((next, commit)) = &pending {
                defer("defer-update", next, cond, commit);
            }
            continue;
        }
        let mut emit = |family, left: String| schedule(family, &left, &right);

        // Bind the predicate independently of the store. A single
        // post-test write and two branch-local writes have different
        // lifetimes for the same pending value.
        let shared = branch("learn_test", &yes, &miss);
        let split = Write::InBranches.finish("learn_test", &store, &yes, &miss);
        for order in [
            format!("{other}{tag}{tested}"),
            format!("{other}{tested}{tag}"),
            format!("{tag}{tested}{other}"),
            format!("{tested}{other}{tag}"),
        ] {
            emit("cached-test", format!("{read}{call}{order}{store}{shared}"));
            emit("cached-test", format!("{read}{call}{order}{split}"));
        }

        if let Some((next, commit)) = &pending {
            // Stage just the RHS. Keep the actual write after both calls.
            let end = Write::InBranches.finish(cond, commit, &yes, &miss);
            for order in [
                format!("{next}{call}{other}{tag}"),
                format!("{call}{next}{other}{tag}"),
                format!("{call}{other}{next}{tag}"),
                format!("{call}{other}{tag}{next}"),
            ] {
                emit("cached-next", format!("{read}{order}{end}"));
            }
            emit(
                "cached-next",
                format!("{read}{call}{other}{tested}{next}{tag}{commit}{shared}"),
            );
        }

        if let Some((copy, guard)) = &input {
            let end = Write::InBranches.finish(guard, &store, &yes, &miss);
            for order in [
                format!("{copy}{call}{other}{tag}"),
                format!("{call}{copy}{other}{tag}"),
                format!("{call}{other}{copy}{tag}"),
                format!("{call}{other}{tag}{copy}"),
            ] {
                emit("cached-input", format!("{read}{order}{end}"));
            }
        }

        // Defer one or both reads to success. The last two versions
        // compute the expression with an operand read on the hit itself.
        let select = |before: &str, on_hit: &str| {
            let end = branch("learn_test", &format!("{on_hit}{store}{yes}"), &fail);
            format!("{read}{call}{before}{tested}{end}")
        };
        emit("cached-hit", select(other, tag));
        emit("cached-hit", select(tag, other));
        emit("cached-hit", select("", &format!("{other}{tag}")));
        points[1 - early][0] = Return;
        let expr = capture(src, field, &operands(points));
        let value = capture_named(
            src,
            hit,
            &[(field, [After, Return]), (extra, [Before, Return])],
            "learn_arg",
        );
        let calc = format!("let learn_arg0 = {};\n", expr.result[0]);
        let load = &value.before[0];
        let result = ret(&value.result[0]);
        for steps in [
            format!("{calc}{load}{store}"),
            format!("{calc}{store}{load}"),
        ] {
            let end = branch("learn_test", &format!("{steps}{result}"), &fail);
            emit("cached-hit", format!("{read}{call}{tested}{end}"));
        }

        // Peel the unsuccessful exit. Both paths must still commit.
        let reject = format!("if !({cond}) {}\n", block(&fail));
        for order in [
            format!("{other}{tag}{reject}"),
            format!("{other}{reject}{tag}"),
            format!("{reject}{other}{tag}"),
        ] {
            emit("cached-miss", format!("{read}{call}{order}{store}{yes}"));
        }
    }
}

#[test]
fn the_test_the_payload_and_the_write_have_separate_obligations() {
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
    let changed = check(&src.replace("s.saved =", "s.a = 6; s.saved ="));
    let predicate = check(&src.replace("s.n = n", "s.limit = n"));
    let payload = check(&src.replace("s.n = n", "s.tag = n"));
    for family in [
        "cached-test",
        "cached-next",
        "cached-input",
        "cached-hit",
        "cached-miss",
        "defer-input",
        "defer-update",
        "defer-hit",
        "defer-fill",
    ] {
        // The noncommutative expression must keep its original argument order.
        assert!(plain.contains(&(family, true)), "{family}");
        assert!(!plain.contains(&(family, false)), "{family}");
        // A read after the first effect still sees the new value.
        assert!(changed.contains(&(family, true)), "{family}");
        assert!(changed.contains(&(family, false)), "{family}");
        // Either the predicate input or the returned field can go stale
        // while the final state agrees on both exits.
        for cases in [&predicate, &payload] {
            assert!(!cases.contains(&(family, true)), "{family}");
            assert!(cases.contains(&(family, false)), "{family}");
        }
    }
}
