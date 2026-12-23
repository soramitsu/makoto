//! Schedule the operands of a binary return argument independently on
//! each arm. Both arms may want the same operand early, but they can
//! observe different values. Keep their snapshots distinct.
use super::super::{block, exit, Block, ExprKind, Source, StmtKind};
use super::{branch, capture, capture_named, join_point, payload, At, Write};
use makoto_syntax::ast::AssignOp;

pub(in super::super) enum Pass {
    Snapshots,
    Relay,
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
    let StmtKind::Let(input) = &choice.kind else {
        return;
    };
    let ExprKind::Match(m) = &input.init.kind else {
        return;
    };
    if !matches!(&m.arms[1].body.kind, ExprKind::Block(bb) if !bb.stmts.is_empty()) {
        return;
    }
    let Some((hit, fields)) = payload::fields(g, &out.name.name) else {
        return;
    };
    let Some(field) = fields.first() else { return };
    let ExprKind::Binary { lhs, rhs, .. } = &field.kind else {
        return;
    };
    let name = &out.name.name;
    let local_step = update.op == AssignOp::Assign
        && matches!(&update.value.kind, ExprKind::Binary { lhs, rhs, .. }
            if matches!(&lhs.kind, ExprKind::Path(p) if &p.name.name != name)
            && matches!(rhs.kind, ExprKind::Int(_)));
    let head = src.lines(base);
    let call = src.lines(std::slice::from_ref(produce));
    let store = src.lines(std::slice::from_ref(write));
    let cond = src.text(g.cond.span);
    let miss = src.tail(b);
    let fail = format!("{store}{miss}");
    let whole = capture_named(src, hit, &[(field, [After; 2])], "learn_arg");
    let ret = format!("return {};\n", whole.result[0]);
    let mut emit = |family, body: String| {
        add(family, format!("{head}{body}"));
        if let Some((last, prior)) = base.split_last() {
            if let Some(guard) = exit(last) {
                add(family, src.lines(prior) + &src.inverted(guard, &body));
            }
        }
    };

    // Always rewrite the two spans in source order. Neither swapping
    // operands nor commuting the operation is valid in general.
    for first in [1, 0] {
        for on_hit in [true, false] {
            let mut steps = [[if on_hit { Return } else { After }, Return]; 2];
            steps[first] = [Match, Return];
            let plan = |expr| capture(src, expr, &[(lhs, steps[0]), (rhs, steps[1])]);
            let a = plan(hit);
            let save = &a.shared;
            let first_hit = |store: &str| {
                if on_hit {
                    let value = &plan(field).result[0];
                    format!("let learn_arg0 = {value};\n{store}{ret}")
                } else {
                    format!("{store}return {};\n", a.result[0])
                }
            };
            let yes = first_hit(&store);
            let end = branch(cond, &yes, &fail);
            let start = format!("{read}{call}{}{end}", a.after[0]);
            for second in [0, 1] {
                let fresh = |expr, other| {
                    let mut points = [[Return, other]; 2];
                    points[second] = [Return, Before];
                    capture_named(
                        src,
                        expr,
                        &[(lhs, points[0]), (rhs, points[1])],
                        "learn_fresh",
                    )
                };
                let z = fresh(hit, Return);
                let fill = z.before[1].as_str();
                let success = format!("return {};\n", z.result[1]);
                let done = Write::AfterTest.finish(cond, &store, &success, &miss);
                let tail = format!("{read}{call}{done}");
                let arms = |left: Option<&str>, right: &str, local: &str| {
                    src.scheduled_arms(
                        choice,
                        [left, Some(right)],
                        false,
                        [local, ""],
                        Some((1, 0, fill)),
                    )
                };
                let late = fresh(hit, After);
                let load = &late.after[1];
                let pass_ret = format!("return {};\n", late.result[1]);
                if matches!(pass, Pass::Relay) {
                    // Let the second arm finish locally. The first can
                    // yield its producer result, or only a successful
                    // result. The intervening read now crosses the match.
                    let expr = src.text(out.init.span);
                    let right = format!("{call}{done}");
                    let mut relay = |family, left: &str, rest: &str| {
                        if let Some(fork) = arms(Some(left), &right, "") {
                            emit(family, format!("{save}{read}let {name} = {fork};\n{rest}"));
                        }
                    };
                    relay("yield-result", expr, &format!("{}{end}", a.after[0]));
                    if on_hit {
                        let early = format!("{call}if !({cond}) {}\n{name}", block(&fail));
                        relay("yield-hit", &early, &yes);
                    }

                    // Schedule the two reads on opposite sides of the
                    // first statement, or compute the argument there.
                    let mut split = |family, left: &str, right: &str, header, at: &str| {
                        let insert = (!at.is_empty()).then_some((1, 1, at));
                        if let Some(fork) = src.scheduled_arms(
                            choice,
                            [Some(left), Some(right)],
                            false,
                            ["", header],
                            insert,
                        ) {
                            emit(family, format!("{save}{fork}\n"));
                        }
                    };
                    let both = Write::AfterTest.finish(cond, &store, &pass_ret, &miss);
                    split(
                        "split-reads",
                        &start,
                        &format!("{read}{call}{both}"),
                        fill,
                        load,
                    );
                    let calc = format!("let learn_arg0 = {};\n", fresh(field, Return).result[1]);
                    let ready = Write::AfterTest.finish(cond, &store, &ret, &miss);
                    split(
                        "split-result",
                        &start,
                        &format!("{read}{call}{ready}"),
                        fill,
                        &calc,
                    );
                    if on_hit {
                        split("late-snapshot", &start, &tail, "", fill);
                        for right in [format!("{fill}{tail}"), format!("{read}{call}{fill}{done}")]
                        {
                            split("late-snapshot", &start, &right, "", "");
                        }
                    }

                    // Stage a local step on just one path. Keep its
                    // assignment at the original branch-specific site.
                    if local_step {
                        let next = format!("let learn_next = {};\n", src.text(update.value.span));
                        let commit = format!("{} = learn_next;\n", src.text(update.place.span));
                        let finish = Write::AfterTest.finish(cond, &commit, &success, &miss);
                        let tested = format!("let learn_test = {cond};\n");
                        let exit = branch("learn_test", &success, &miss);
                        for right in [
                            format!("{read}{next}{call}{finish}"),
                            format!("{read}{call}{next}{finish}"),
                            format!("{read}{call}{tested}{next}{commit}{exit}"),
                        ] {
                            split("second-step", &start, &right, fill, "");
                        }
                        let ok = first_hit(&commit);
                        let end = branch(cond, &ok, &format!("{commit}{miss}"));
                        for begin in [format!("{next}{call}"), format!("{call}{next}")] {
                            let left = format!("{read}{begin}{}{end}", a.after[0]);
                            split("first-step", &left, &tail, fill, "");
                        }
                    }
                    continue;
                }
                // Try yielding the input from the first arm alone. Keep
                // the second arm's snapshot inside its preamble.
                if on_hit {
                    if let Some(fork) = arms(None, &tail, "") {
                        let key = &input.name.name;
                        emit("hit-input", format!("{save}let {key} = {fork};\n{start}"));
                    }
                }
                if let Some(fork) = arms(Some(&start), &tail, save) {
                    emit("arm-snapshots", format!("{fork}\n"));
                }
                let mut split = |family, right: &str| {
                    if let Some(fork) = arms(Some(&start), right, "") {
                        emit(family, format!("{save}{fork}\n"));
                    }
                };
                // Opposite choices with the original second exit
                // already occur in the earlier single-arm searches.
                if first == second {
                    split("same-operand", &tail);
                }

                // Try loading the other operand on either side of the
                // predicate. In both cases the write follows the test.
                let tested = format!("let learn_test = {cond};\n");
                let finish = branch("learn_test", &pass_ret, &miss);
                for part in [format!("{load}{tested}"), format!("{tested}{load}")] {
                    split("fill-both", &format!("{read}{call}{part}{store}{finish}"));
                }

                // The expression can be formed independently on the
                // two arms. Even a hit-only result can become stale if
                // the store overwrites a component of the argument.
                let value = &fresh(field, Return).result[1];
                let compute = format!("let learn_arg0 = {value};\n");
                let ready = branch("learn_test", &ret, &miss);
                let local = branch(cond, &format!("{compute}{store}{ret}"), &fail);
                for last in [
                    format!("{compute}{tested}{store}{ready}"),
                    format!("{tested}{compute}{store}{ready}"),
                    local,
                ] {
                    split("path-results", &format!("{read}{call}{last}"));
                }
                if on_hit {
                    for order in [Write::InBranches, Write::BeforeTest] {
                        let exit = order.finish(cond, &store, &success, &miss);
                        split("hit-store", &format!("{read}{call}{exit}"));
                    }
                    // Stage a second read inside the success branch
                    // before or after updating the receiver.
                    for parts in [format!("{load}{store}"), format!("{store}{load}")] {
                        let exit = branch(cond, &format!("{parts}{pass_ret}"), &fail);
                        split("hit-reads", &format!("{read}{call}{exit}"));
                    }
                }
            }
        }
    }
}

#[test]
fn independent_snapshots_preserve_order_and_reject_stale_values() {
    let src = r#"
        #[derive(Copy)]
        struct State { x: u8, a: u8, b: u8, limit: u8, saved: Option<u8> }
        #[derive(Copy)]
        enum Event { Idle, Hit(u8, u8) }
        fn produce(s: &State, n: u8, x: u8) -> u8 { n ^ x }
        fn test(v: u8, limit: &u8) -> bool { v == limit }
        fn exact(s: &mut State) -> Event {
            if s.x == 8 { return Event::Idle; }
            let n = match s.saved {
                Some(v) => v,
                None => { s.saved = Some(2u8); 2u8 }
            };
            let x = s.x;
            let out = produce(&s, n, x);
            s.x = x +% 1;
            if test(out, &s.limit) { return Event::Hit(out, s.a -% s.b); }
            Event::Idle
        }
        fn preview(t: &mut State) -> Event { 99 }
        fn main() {}
    "#;
    let check = super::super::tests::check_schedules;
    let original = check(src);
    let filled = check(&src.replace("s.saved =", "s.a = 6; s.saved ="));
    let written = check(&src.replace("s.x = x", "s.a = x"));
    for family in [
        "hit-input",
        "arm-snapshots",
        "same-operand",
        "fill-both",
        "path-results",
        "hit-store",
        "hit-reads",
        "yield-result",
        "yield-hit",
        "split-reads",
        "split-result",
        "second-step",
        "first-step",
    ] {
        // Subtraction catches a reversal of the operand order.
        assert!(original.contains(&(family, true)), "{family}");
        assert!(!original.contains(&(family, false)), "{family}");
        // Only the second arm's early read of a is stale.
        assert!(filled.contains(&(family, true)), "{family}");
        assert!(filled.contains(&(family, false)), "{family}");
        // The first arm observes a before the final assignment in both
        // schedules, including when it computes the result on a hit.
        assert!(written.contains(&(family, false)), "{family}");
        assert!(!written.contains(&(family, true)), "{family}");
    }
    // These snapshots follow the first effect, but can still be stale
    // if a later statement updates the same field.
    assert!(filled.contains(&("late-snapshot", true)));
    assert!(!filled.contains(&("late-snapshot", false)));
    let changed = check(&src.replace("2u8); 2u8", "2u8); s.a = 6; 2u8"));
    assert!(changed.contains(&("late-snapshot", false)));
    let step = check(&src.replace("s.saved =", "s.x = 6; s.saved ="));
    for family in ["yield-result", "yield-hit"] {
        assert!(step.contains(&(family, false)));
        assert!(!step.contains(&(family, true)));
    }
}
