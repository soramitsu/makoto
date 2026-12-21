//! Vary the lifetime of the second operand when the first is already
//! saved across a match. Either arm can keep its own late read. Try
//! finishing the second arm locally and continuing from the first.
use super::super::{block, exit, Block, ExprKind, Source, StmtKind};
use super::{branch, capture, join_point, payload, At, Write};
use makoto_syntax::ast::PatternKind;

pub(in super::super) fn propose(
    src: &Source<'_>,
    b: &Block,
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
    let StmtKind::Let(input) = &choice.kind else {
        return;
    };
    let ExprKind::Match(m) = &input.init.kind else {
        return;
    };
    let name = &out.name.name;
    let Some((hit, fields)) = payload::fields(g, name) else {
        return;
    };
    let Some(field) = fields.first() else {
        return;
    };
    let ExprKind::Binary { lhs, rhs, .. } = &field.kind else {
        return;
    };
    let reversible = !m
        .arms
        .iter()
        .any(|arm| matches!(arm.pattern.kind, PatternKind::Wildcard));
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

    for early in [1, 0] {
        // Keep the replacements in source order. The early operand is
        // re-read at return on the second path, even on a successful hit.
        let plan = |first| {
            let mut points = [[first, After]; 2];
            points[early] = [Match, Return];
            capture(src, hit, &[(lhs, points[0]), (rhs, points[1])])
        };
        let pair = plan(After);
        let save = &pair.shared;
        let load = &pair.after[0];
        let yes = format!("return {};\n", pair.result[0]);
        let hit = format!("return {};\n", pair.result[1]);
        let done = Write::InBranches.finish(cond, &store, &yes, &miss);
        let end = Write::AfterTest.finish(cond, &store, &hit, &miss);
        let first = format!("{read}{call}{load}{done}");
        let second = format!("{read}{call}{}{end}", pair.after[1]);
        let mut split = |family, shared: &str, a: &str, z: &str, insert| {
            if let Some(fork) =
                src.scheduled_arms(choice, [Some(a), Some(z)], false, [""; 2], insert)
            {
                emit(family, format!("{shared}{fork}\n"));
            }
        };

        // Lift the intervening read on the first path only. The other
        // path still reads after its original preamble.
        if !read.is_empty() {
            let start = format!("{call}{load}{done}");
            for shared in [format!("{read}{save}"), format!("{save}{read}")] {
                split("pair-counter", &shared, &start, &second, None);
            }
        }

        // Crossing an arm's own effects is speculative. Try both sides
        // of its first statement and both sides of the intervening read.
        let late = &pair.after[1];
        for at in 0..2 {
            let z = format!("{read}{call}{end}");
            split("pair-fill", save, &first, &z, Some((1, at, late.as_str())));
        }
        for before in [format!("{late}{read}"), format!("{read}{late}")] {
            split(
                "pair-fill",
                save,
                &first,
                &format!("{before}{call}{end}"),
                None,
            );
        }

        // Keep the second path fixed. Delay the first arm's late read
        // until the predicate, the commit or just the successful exit.
        let after = branch("learn_test", &yes, &miss);
        for steps in [format!("{load}{store}"), format!("{store}{load}")] {
            let a = format!("{read}{call}let learn_test = {cond};\n{steps}{after}");
            split("pair-test", save, &a, &second, None);
            let local = branch(cond, &format!("{steps}{yes}"), &format!("{store}{miss}"));
            split(
                "pair-hit",
                save,
                &format!("{read}{call}{local}"),
                &second,
                None,
            );
        }
        let success = format!("{store}{yes}");
        let failure = format!("{store}{miss}");
        let inverted = format!("!({cond})");
        for tail in [
            branch(&inverted, &failure, &success),
            format!("if {cond} {}\n{failure}", block(&success)),
            format!("if {inverted} {}\n{success}", block(&failure)),
            Write::AfterTest.finish(cond, &store, &yes, &miss),
        ] {
            let a = format!("{read}{call}{load}{tail}");
            split("pair-exit", save, &a, &second, None);
        }

        // Conversely, keep the first path's two captures and move only
        // the second arm's late read relative to its test and write.
        for at in 0..3 {
            let mut slots = [""; 3];
            slots[at] = late;
            let [tested, committed, on_hit] = slots;
            let tail = branch("learn_test", &format!("{on_hit}{hit}"), &miss);
            let z =
                format!("{read}{call}let learn_test = {cond};\n{tested}{store}{committed}{tail}");
            split("pair-late", save, &first, &z, None);
        }

        // Only the first arm reaches these continuations. It can yield
        // the original input or the producer result to the outer block.
        for reverse in [false, true] {
            if reverse && !reversible {
                continue;
            }
            if reverse {
                let fork = src
                    .ordered_arms(choice, [Some(&first), Some(&second)], true)
                    .unwrap();
                emit("pair-reverse", format!("{save}{fork}\n"));
            }
            for reads in [&pair, &plan(Return)] {
                let yes = format!("return {};\n", reads.result[0]);
                let tail = Write::InBranches.finish(cond, &store, &yes, &miss);
                let finish = format!("{}{tail}", reads.after[0]);
                let fork = src
                    .ordered_arms(choice, [None, Some(&second)], reverse)
                    .unwrap();
                let key = &input.name.name;
                emit(
                    "first-input",
                    format!("{save}let {key} = {fork};\n{read}{call}{finish}"),
                );
                let expr = src.text(out.init.span);
                let fork = src
                    .ordered_arms(choice, [Some(expr), Some(&second)], reverse)
                    .unwrap();
                emit(
                    "first-produced",
                    format!("{save}{read}let {name} = {fork};\n{finish}"),
                );
            }
        }
    }

    // Cross the second arm's early read with different first-arm
    // snapshots. Compare sharing an operand with reading it again
    // either before the fill or after the producer.
    for (one, two, also_after) in [
        ([Match, After], [After, Return], true),
        ([Match, Match], [After, After], true),
        ([Match, Match], [After, Return], true),
        ([Match, Return], [Before, After], false),
        ([After, Return], [Return, After], false),
        ([Before, Return], [Return, After], false),
        ([Return; 2], [After; 2], false),
    ] {
        for points in [[one, two], [two, one]] {
            let pair = capture(src, hit, &[(lhs, points[0]), (rhs, points[1])]);
            let yes = pair.result.map(|expr| format!("return {expr};\n"));
            let first = format!(
                "{read}{}{call}{}{}",
                pair.before[0],
                pair.after[0],
                Write::InBranches.finish(cond, &store, &yes[0], &miss)
            );
            let end = Write::AfterTest.finish(cond, &store, &yes[1], &miss);
            let shared = &pair.shared;
            let load = &pair.after[1];
            if also_after {
                let second = format!("{read}{call}{load}{end}");
                let fork = src.distribute(choice, [&first, &second]).unwrap();
                emit("shared-pair", format!("{shared}{fork}\n"));
            }
            if !load.is_empty() {
                let second = format!("{read}{call}{end}");
                let arms = [Some(first.as_str()), Some(second.as_str())];
                if let Some(fork) =
                    src.scheduled_arms(choice, arms, false, [""; 2], Some((1, 0, load)))
                {
                    emit("fill-cross", format!("{shared}{fork}\n"));
                }
            }
        }
    }
}

#[test]
fn either_arm_can_invalidate_a_moved_read() {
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
    assert!(valid.contains(&("pair-fill", false)));
    assert!(valid.contains(&("pair-fill", true)));
    for family in ["shared-pair", "fill-cross"] {
        assert!(valid.contains(&(family, true)));
        assert!(valid.contains(&(family, false)));
    }
    for family in [
        "pair-counter",
        "pair-test",
        "pair-hit",
        "pair-exit",
        "pair-late",
        "pair-reverse",
        "first-input",
        "first-produced",
    ] {
        assert!(valid.contains(&(family, true)), "{family}");
        assert!(!valid.contains(&(family, false)), "{family}");
    }

    // Only a read after the first arm's preamble observes the new x.
    let changed = check(&src.replace("Some(v) => v", "Some(v) => { s.x = 6; v }"));
    for family in ["pair-counter", "first-produced"] {
        assert!(changed.contains(&(family, false)));
        assert!(!changed.contains(&(family, true)));
    }
    assert!(changed.contains(&("first-input", true)));
    assert!(!changed.contains(&("first-input", false)));

    // A cached success can now observe a stale operand even with a
    // correct final store. The fresh path needs its own check too.
    let written = check(&src.replace("s.x = x +% 1;", "s.a = x +% 1;"));
    for family in ["pair-hit", "pair-test", "pair-late", "pair-exit"] {
        assert!(written.contains(&(family, false)), "{family}");
        assert!(!written.contains(&(family, true)), "{family}");
    }
}
