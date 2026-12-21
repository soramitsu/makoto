//! Combine an early operand used on the first path with a separately
//! scheduled read on the second. Keep the producer and predicate opaque.
use super::super::{block, exit, Block, ExprKind, Source, StmtKind};
use super::{branch, capture, capture_named, join_point, payload, At, Write};
use makoto_syntax::ast::AssignOp;

pub(in super::super) fn propose(
    src: &Source<'_>,
    b: &Block,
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
    let name = &out.name.name;
    let Some((base, choice, read, _)) = join_point(src, prefix, out) else {
        return;
    };
    let StmtKind::Let(input) = &choice.kind else {
        return;
    };
    let Some((hit, fields)) = payload::fields(g, name) else {
        return;
    };
    let Some(field) = fields.first() else {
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
    let mut emit = |family, body: String| {
        add(family, format!("{head}{body}"));
        if let Some((last, prior)) = base.split_last() {
            if let Some(guard) = exit(last) {
                add(family, src.lines(prior) + &src.inverted(guard, &body));
            }
        }
    };

    for (early, late) in [(lhs, rhs), (rhs, lhs)] {
        let left = capture(src, hit, &[(early, [Match, Return])]);
        let right = capture_named(src, hit, &[(late, [Return, After])], "learn_late");
        let save = &left.shared;
        let load = &right.after[1];
        let yes = format!("return {};\n", left.result[0]);
        let first_end = Write::InBranches.finish(cond, &store, &yes, &miss);
        let first = format!("{read}{call}{first_end}");
        let second_hit = format!("return {};\n", right.result[1]);
        let second_end = Write::AfterTest.finish(cond, &store, &second_hit, &miss);
        let mut split = |family, second: String, insert| {
            let arms = [Some(first.as_str()), Some(second.as_str())];
            if let Some(fork) = src.scheduled_arms(choice, arms, false, [""; 2], insert) {
                emit(family, format!("{save}{fork}\n"));
            }
        };

        // Try a read around each arm's initial effects. A write to the
        // same field must rule out the earlier positions at proof time.
        for at in 0..2 {
            split(
                "arm-operand",
                format!("{read}{call}{second_end}"),
                Some((1, at, load.as_str())),
            );
        }
        for before in [format!("{load}{read}"), format!("{read}{load}")] {
            split("arm-operand", format!("{before}{call}{second_end}"), None);
        }

        // Move the computation of a local integer step, never its commit.
        if update.op == AssignOp::Assign
            && matches!(&update.value.kind,
            ExprKind::Binary { lhs, rhs, .. }
                if matches!(&lhs.kind, ExprKind::Path(p) if &p.name.name != name)
                && matches!(rhs.kind, ExprKind::Int(_)))
        {
            let next = format!("let learn_next = {};\n", src.text(update.value.span));
            let commit = format!("{} = learn_next;\n", src.text(update.place.span));
            let end = Write::AfterTest.finish(cond, &commit, &second_hit, &miss);
            for steps in [
                format!("{next}{call}{load}"),
                format!("{call}{next}{load}"),
                format!("{call}{load}{next}"),
            ] {
                split("operand-step", format!("{read}{steps}{end}"), None);
            }
        }

        // Keep one complete path fixed while changing how the other
        // commits and returns. A negated test exchanges the two exits.
        let pre = format!("{read}{call}{load}");
        for order in [Write::InBranches, Write::BeforeTest] {
            let end = order.finish(cond, &store, &second_hit, &miss);
            split("operand-write", format!("{pre}{end}"), None);
        }
        let bound = format!("{pre}let learn_test = {cond};\n{store}");
        for end in [
            branch("!learn_test", &miss, &second_hit),
            format!("if !learn_test {}\n{second_hit}", block(&miss)),
            format!("if learn_test {}\n{miss}", block(&second_hit)),
        ] {
            split("operand-exit", format!("{bound}{end}"), None);
        }

        // Only the second path reaches the continuation. It can yield
        // the match input or the producer result. Try sharing the
        // intervening read or repeating it after the producer.
        for (shared, header) in [(save.as_str(), ""), ("", save.as_str())] {
            let arms = |a: &str, z: Option<&str>| {
                src.scheduled_arms(choice, [Some(a), z], false, [header, ""], None)
                    .unwrap()
            };
            let fork = arms(&first, None);
            let input = &input.name.name;
            emit(
                "yield-input",
                format!("{shared}let {input} = {fork};\n{pre}{second_end}"),
            );
            let expr = src.text(out.init.span);
            let fork = arms(&format!("{call}{first_end}"), Some(expr));
            emit(
                "yield-produced",
                format!("{shared}{read}let {name} = {fork};\n{load}{second_end}"),
            );
            if !read.is_empty() {
                let fork = arms(&first, Some(&format!("{read}{expr}")));
                emit(
                    "yield-produced",
                    format!("{shared}let {name} = {fork};\n{read}{load}{second_end}"),
                );
            }
        }
    }

    // Both operands may have bindings on one path. Replace disjoint
    // projections in source order, even when the right side moves first.
    for (a, b) in [
        ([Match, Return], [After, After]),
        ([Match, Return], [Before, After]),
        ([Match, After], [Return, After]),
        ([Before, Return], [Return, After]),
        ([After, Return], [Return, After]),
        ([After, After], [Return, After]),
    ] {
        for points in [[a, b], [b, a]] {
            let reads = capture(src, hit, &[(lhs, points[0]), (rhs, points[1])]);
            let arms = [0, 1].map(|i| {
                let yes = format!("return {};\n", reads.result[i]);
                let end =
                    [Write::InBranches, Write::AfterTest][i].finish(cond, &store, &yes, &miss);
                format!("{read}{}{call}{}{end}", reads.before[i], reads.after[i])
            });
            let fork = src.distribute(choice, [&arms[0], &arms[1]]).unwrap();
            emit("paired-reads", format!("{}{fork}\n", reads.shared));
        }
    }

    // Now hold the second path fixed. The first path can read the
    // same operand after the call or use the other operand from before
    // the match. Change only the first path's test and write order.
    for (same, other) in [(lhs, rhs), (rhs, lhs)] {
        let both = capture(src, hit, &[(same, [After; 2])]);
        let outer = capture(src, hit, &[(other, [Match, Return])]);
        let yes = format!("return {};\n", both.result[1]);
        let finish = Write::AfterTest.finish(cond, &store, &yes, &miss);
        let last = format!("{read}{call}{}{finish}", both.after[1]);
        let mut fork = |family, shared: &str, first: &str| {
            let arms = src.distribute(choice, [first, &last]).unwrap();
            emit(family, format!("{shared}{arms}\n"));
        };
        for first in [&both, &outer] {
            let yes = format!("return {};\n", first.result[0]);
            let load = &first.after[0];
            for order in [Write::AfterTest, Write::BeforeTest] {
                let end = order.finish(cond, &store, &yes, &miss);
                fork(
                    "first-commit",
                    &first.shared,
                    &format!("{read}{call}{load}{end}"),
                );
            }
            if !read.is_empty() {
                // Lift only the first arm's intervening read. The second
                // must still observe any change made in its preamble.
                let end = Write::InBranches.finish(cond, &store, &yes, &miss);
                let start = format!("{call}{load}{end}");
                fork("first-read", &format!("{read}{}", first.shared), &start);
                if !first.shared.is_empty() {
                    fork("first-read", &format!("{}{read}", first.shared), &start);
                }
            }
        }
        for value in [same, other] {
            let saved = capture(src, hit, &[(value, [After, Return])]);
            let load = &saved.after[0];
            let yes = format!("return {};\n", saved.result[0]);
            let late = branch("learn_test", &yes, &miss);
            for steps in [format!("{load}{store}"), format!("{store}{load}")] {
                let first = format!("{read}{call}let learn_test = {cond};\n{steps}{late}");
                fork("late-first", "", &first);
            }
            let local = branch(
                cond,
                &format!("{load}{store}{yes}"),
                &format!("{store}{miss}"),
            );
            fork("late-first", "", &format!("{read}{call}{local}"));
        }
    }
}

#[test]
fn moving_reads_across_an_arm_or_its_call_needs_full_state_proof() {
    let src = r#"
        #[derive(Copy)]
        struct State { a: u8, b: u8, x: u8, saved: Option<u8> }
        #[derive(Copy)]
        enum Event { Idle, Hit(u8, u8) }
        fn read(s: &State, n: u8, x: u8) -> bool { n == x }
        fn exact(s: &mut State) -> Event {
            if s.x == 8 { return Event::Idle; }
            let n = match s.saved {
                Some(v) => v,
                None => { s.a = 7; s.saved = Some(2); 2u8 }
            };
            let x = s.x;
            let ok = read(&s, n, x);
            s.x = x +% 1;
            if ok { return Event::Hit(x, s.a ^ s.b); }
            Event::Idle
        }
        fn preview(t: &mut State) -> Event { 99 }
        fn main() {}
    "#;
    let check = super::super::tests::check_schedules;
    let valid = check(src);
    assert!(valid.contains(&("arm-operand", true)));
    assert!(valid.contains(&("arm-operand", false)));
    for family in [
        "first-commit",
        "first-read",
        "late-first",
        "operand-step",
        "operand-write",
        "operand-exit",
        "yield-input",
        "yield-produced",
        "paired-reads",
    ] {
        assert!(valid.contains(&(family, true)), "{family}");
        assert!(!valid.contains(&(family, false)), "{family}");
    }
    // Sharing x across both arms observes the old x on a cache fill.
    // Reading x in each arm and again after a pure call remains valid.
    let changed = check(&src.replace("s.a = 7;", "s.x = 7;"));
    assert!(changed.contains(&("yield-produced", false)));
    assert!(changed.contains(&("yield-produced", true)));
    assert!(changed.contains(&("first-read", true)));
    let written = check(&src.replace("s.x = x +% 1;", "s.a = x +% 1;"));
    assert!(written.contains(&("late-first", false)));
    assert!(written.contains(&("late-first", true)));
    // A mutable opaque call may change *either* operand. Its body is
    // irrelevant. Only schedules that wait for the call on both paths
    // can prove the result in this fixture.
    let mutated = check(
        &src.replace("read(s: &State", "read(s: &mut State")
            .replace("read(&s,", "read(&mut s,")
            .replace("n == x", "s.a = 9; n == x"),
    );
    for family in ["operand-step", "yield-input", "yield-produced"] {
        assert!(mutated.contains(&(family, false)), "{family}");
        assert!(!mutated.contains(&(family, true)), "{family}");
    }
    assert!(mutated.contains(&("paired-reads", false)));
    assert!(mutated.contains(&("paired-reads", true)));
}
