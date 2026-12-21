//! Allow the two arms to save different parts of one return expression.
//! In particular, an early read on the first path need not dominate the
//! call on the second. Calls and the effects of each arm stay in order.
use super::super::{block, exit, Block, ExprKind, Source, StmtKind};
use super::{branch, capture, capture_named, join_point, payload, At, Write};
use makoto_syntax::ast::PatternKind;

pub(in super::super) fn propose(
    src: &Source<'_>,
    b: &Block,
    add: &mut impl FnMut(&'static str, String),
) {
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
    let StmtKind::Let(binding) = &choice.kind else {
        return;
    };
    let ExprKind::Match(m) = &binding.init.kind else {
        return;
    };
    let Some((hit, fields)) = payload::fields(g, &out.name.name) else {
        return;
    };
    let Some(&field) = fields.first() else {
        return;
    };
    let ExprKind::Binary { lhs, rhs, .. } = &field.kind else {
        return;
    };
    let reversible = !m
        .arms
        .iter()
        .any(|arm| matches!(arm.pattern.kind, PatternKind::Wildcard));
    let movable = matches!(m.scrutinee.kind, ExprKind::Field { .. } | ExprKind::Path(_));
    let head = src.lines(base);
    let guard = base.split_last().and_then(|(last, prior)| {
        Some((
            src.lines(prior),
            exit(last)?,
            src.lines(std::slice::from_ref(last)),
        ))
    });
    let call = src.lines(std::slice::from_ref(produce));
    let store = src.lines(std::slice::from_ref(write));
    let cond = src.text(g.cond.span);
    let miss = src.tail(b);
    let name = &out.name.name;
    for early in [lhs, rhs] {
        let left = capture(src, hit, &[(early, [At::Match, At::Return])]);
        let save = left.shared.as_str();
        let yes = format!("return {};\n", left.result[0]);
        let done = Write::InBranches.finish(cond, &store, &yes, &miss);
        let local = format!("{call}{done}");
        let first = format!("{read}{local}");

        for late in [lhs.as_ref(), rhs.as_ref(), field] {
            let right = capture_named(src, hit, &[(late, [At::Return, At::After])], "learn_late");
            let yes = format!("return {};\n", right.result[1]);
            let reload = &right.after[1];
            let done = Write::AfterTest.finish(cond, &store, &yes, &miss);
            let second = format!("{read}{call}{reload}{done}");
            let ends = [Some(first.as_str()), Some(second.as_str())];

            for reverse in [false, true] {
                if reverse && !reversible {
                    continue;
                }
                // A guard may move inside both arms only if it still
                // precedes every original arm effect. Try the early read
                // on either side of that guard in just the first arm.
                if let Some((prior, _, stop)) = &guard {
                    if movable {
                        for pre in [format!("{save}{stop}"), format!("{stop}{save}")] {
                            let arms = src
                                .scheduled_arms(choice, ends, reverse, [&pre, stop], None)
                                .unwrap();
                            add("guarded-operand", format!("{prior}{arms}\n"));
                        }
                    }
                }
                for (shared, header) in [(save, ""), ("", save)] {
                    let fork = src
                        .scheduled_arms(choice, ends, reverse, [header, ""], None)
                        .unwrap();
                    let body = format!("{shared}{fork}\n");
                    add("separate-operand", format!("{head}{body}"));
                    if let Some((prior, gate, _)) = &guard {
                        add("nested-operand", prior.clone() + &src.inverted(gate, &body));
                    }

                    // Only a hit on the second path leaves the match.
                    // The producer result and intervening read then
                    // remain available for the final constructor.
                    let leave = block(&miss);
                    let carry = format!(
                        "{call}let learn_test = {cond};\n{store}if !learn_test {leave}\n{name}"
                    );
                    let fork = src
                        .scheduled_arms(
                            choice,
                            [Some(&local), Some(&carry)],
                            reverse,
                            [header, ""],
                            None,
                        )
                        .unwrap();
                    add(
                        "single-hit",
                        format!("{head}{shared}{read}let {name} = {fork};\n{reload}{yes}"),
                    );
                }
            }
        }
    }

    // Keep the first path fixed and vary how long the other operand
    // is live on the second. Binding after the test, after the store,
    // or in the hit alone is observable if a call or store changes it.
    for (early, late) in [(lhs, rhs), (rhs, lhs)] {
        let left = capture(src, hit, &[(early, [At::Match, At::Return])]);
        let right = capture_named(src, hit, &[(late, [At::Return, At::After])], "learn_late");
        let yes = format!("return {};\n", left.result[0]);
        let done = Write::InBranches.finish(cond, &store, &yes, &miss);
        let first = format!("{read}{call}{done}");
        for at in 0..4 {
            let mut slots = ["", "", "", ""];
            slots[at] = &right.after[1];
            let [after_call, after_test, after_store, on_hit] = slots;
            let yes = format!("{on_hit}return {};\n", right.result[1]);
            let done = branch("learn_test", &yes, &miss);
            let second = format!("{read}{call}{after_call}let learn_test = {cond};\n{after_test}{store}{after_store}{done}");
            let fork = src.distribute(choice, [&first, &second]).unwrap();
            let save = &left.shared;
            if at == 0 {
                if let Some((prior, gate, stop)) = &guard {
                    add("before-guard", format!("{prior}{save}{stop}{fork}\n"));
                    add(
                        "before-guard",
                        format!("{prior}{save}{}", src.inverted(gate, &fork)),
                    );
                }
            } else {
                let body = format!("{save}{fork}\n");
                add("late-operand", format!("{head}{body}"));
                if let Some((prior, gate, _)) = &guard {
                    add("late-operand", prior.clone() + &src.inverted(gate, &body));
                }
            }
        }
    }
}

#[test]
fn separate_reads_still_observe_the_fill_and_the_final_write() {
    let src = r#"
        #[derive(Copy)]
        struct State { a: u8, b: u8, x: u8, saved: Option<u8> }
        #[derive(Copy)]
        enum Event { Idle, Hit(u8, u8) }
        fn read(s: &State, n: u8, x: u8) -> bool { n == x }
        fn exact(s: &mut State) -> Event {
            if s.x == 6 { s.x = 5; return Event::Idle; }
            let n = match s.saved {
                Some(v) => v,
                None => { s.a = 7; 2u8 }
            };
            let x = s.x;
            let ok = read(&s, n, x);
            s.x = 3;
            if ok { return Event::Hit(x, s.a ^ s.b); }
            Event::Idle
        }
        fn preview(t: &mut State) -> Event { 99 }
        fn main() {}
    "#;
    let check = super::super::tests::check_schedules;
    let valid = check(src);
    let stale = check(&src.replace("s.x = 3;", "s.a = 3;"));
    for family in [
        "guarded-operand",
        "separate-operand",
        "nested-operand",
        "single-hit",
        "before-guard",
        "late-operand",
    ] {
        assert!(valid.contains(&(family, true)), "{family}");
        assert!(!valid.contains(&(family, false)), "{family}");
        assert!(stale.contains(&(family, false)), "{family}");
    }
    // Only single-hit lifts x above the assignment on the second path.
    let changed = check(&src.replace("s.a = 7;", "s.x = 7;"));
    assert!(changed.contains(&("single-hit", false)));
    assert!(!changed.contains(&("single-hit", true)));
    assert!(changed.contains(&("guarded-operand", true)));
}
