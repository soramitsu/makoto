//! Keep the predicate's original borrows and vary the join point independently
//! of how each side orders the write. A lifted read can be invalidated by an
//! arm, and an early predicate can miss a write. Both need full-state replay.
use super::continuations::{branch, join_point};
use super::{exit, Block, ExprKind, Source, StmtKind};
use makoto_syntax::ast::{AssignOp, PatternKind};

pub(super) fn propose(src: &Source<'_>, b: &Block, add: &mut impl FnMut(&'static str, String)) {
    let [prefix @ .., produce, write, test] = b.stmts.as_slice() else {
        return;
    };
    let (StmtKind::Let(output), StmtKind::Assign(update), Some(g), Some(_)) =
        (&produce.kind, &write.kind, exit(test), &b.tail)
    else {
        return;
    };
    if !matches!(output.init.kind, ExprKind::Call(_)) {
        return;
    }
    let Some((base, choice, read, join)) = join_point(src, prefix, output) else {
        return;
    };
    let StmtKind::Let(binding) = &choice.kind else {
        return;
    };
    let ExprKind::Match(m) = &binding.init.kind else {
        return;
    };
    let head = src.lines(base);
    let call = src.lines(std::slice::from_ref(produce));
    let store = src.lines(std::slice::from_ref(write));
    let yes = src.lines(&g.then_block.stmts);
    let no = src.tail(b);
    let cond = src.text(g.cond.span);
    let direct = src.rest(b, prefix.len() + 1);
    let delayed = |store: &str| branch(cond, &format!("{store}{yes}"), &format!("{store}{no}"));
    let sunk = delayed(&store);
    let bound = format!(
        "let learn_test = {cond};\n{store}{}",
        branch("learn_test", &yes, &no)
    );
    let name = &output.name.name;
    let expr = src.text(output.init.span);
    let joined = format!("let {name} = {join};\n");

    // Join after the call on one path only. The opposite arm either
    // finishes outright or leaves just its original input for the call.
    for arm in 0..2 {
        for (local, shared) in [
            (&sunk, &direct),
            (&direct, &sunk),
            (&sunk, &bound),
            (&bound, &sunk),
        ] {
            let early = format!("{call}{local}");
            let mut sides = [expr; 2];
            sides[arm] = &early;
            let fork = src.distribute(choice, sides).unwrap();
            add(
                "partial-join",
                format!("{head}{read}let {name} = {fork};\n{shared}"),
            );

            let full = format!("{read}{early}");
            let mut sides = [None; 2];
            sides[arm] = Some(full.as_str());
            let fork = src.rewrite_arms(choice, sides).unwrap();
            add(
                "partial-input",
                format!(
                    "{head}let {} = {fork};\n{read}{call}{shared}",
                    binding.name.name
                ),
            );
        }
    }

    // Keep the two-arm assignment orders independent of both the location
    // of the field read and the source order of the arms. Avoid moving a
    // catch-all pattern before a more specific pattern.
    for reverse in [false, true] {
        if reverse
            && m.arms
                .iter()
                .any(|a| matches!(a.pattern.kind, PatternKind::Wildcard))
        {
            continue;
        }
        for hoist in [false, true] {
            if hoist && read.is_empty() {
                continue;
            }
            let (before, inside) = if hoist {
                (read.as_str(), "")
            } else {
                ("", read.as_str())
            };
            for (left, right) in [
                (&sunk, &direct),
                (&direct, &sunk),
                (&sunk, &bound),
                (&bound, &sunk),
                (&direct, &bound),
                (&bound, &direct),
            ] {
                // The plain split already covers both original/sunk orders.
                if !reverse && !hoist && left != &bound && right != &bound {
                    continue;
                }
                let a = format!("{inside}{call}{left}");
                let z = format!("{inside}{call}{right}");
                let split = src
                    .ordered_arms(choice, [Some(&a), Some(&z)], reverse)
                    .unwrap();
                let family = if reverse {
                    "reverse-split"
                } else if hoist {
                    "lift-split"
                } else {
                    "bind-split"
                };
                add(family, format!("{head}{before}{split}\n"));
            }
        }
        if reverse {
            let fork = src.ordered_arms(choice, [Some(expr); 2], true).unwrap();
            for tail in [&direct, &sunk, &bound] {
                add(
                    "reverse-join",
                    format!("{head}{read}let {name} = {fork};\n{tail}"),
                );
            }
        }
    }

    // Stage a computed RHS on either side of the joined call. Keep the
    // commit inside each branch. A plain literal needs its destination type.
    if update.op == AssignOp::Assign && matches!(update.value.kind, ExprKind::Binary { .. }) {
        let next = format!("let learn_next = {};\n", src.text(update.value.span));
        let commit = format!("{} = learn_next;\n", src.text(update.place.span));
        let finish = delayed(&commit);
        add("stage-join", format!("{head}{read}{next}{joined}{finish}"));
        add("stage-join", format!("{head}{read}{joined}{next}{finish}"));
        let late = format!("{call}{finish}");
        let early = format!("{call}{commit}{}", src.rest(b, prefix.len() + 2));
        for arms in [[late.as_str(), early.as_str()], [&early, &late]] {
            let fork = src.distribute(choice, arms).unwrap();
            add("stage-split", format!("{head}{read}{next}{fork}\n"));
        }
    }
    if (1..=8).contains(&base.len()) && base.iter().all(|s| exit(s).is_some()) {
        let first = format!("{read}{call}{sunk}");
        let second = format!("{read}{call}{direct}");
        let split = src.distribute(choice, [&first, &second]).unwrap();
        for (family, mut tree) in [
            ("guard-join", format!("{read}{joined}{sunk}")),
            ("guard-split", format!("{split}\n")),
        ] {
            for (i, s) in base.iter().enumerate().rev() {
                tree = src.inverted(exit(s).unwrap(), &tree);
                add(family, src.lines(&base[..i]) + &tree);
            }
        }
    }

    // Keep a return field live across the producer in just one arm,
    // both arms, or the join. The unmodified arm still reads it at exit.
    for (reads, value) in super::payload::variants(src, g, name) {
        let hit = format!("return {value};\n");
        let late = branch(cond, &format!("{store}{hit}"), &format!("{store}{no}"));
        let early = format!("{store}{}", branch(cond, &hit, &no));
        let left = format!("{read}{call}{sunk}");
        let right = format!("{read}{call}{direct}");
        let captured_left = format!("{read}{reads}{call}{late}");
        let captured_right = format!("{read}{reads}{call}{early}");
        for arms in [
            [captured_left.as_str(), right.as_str()],
            [left.as_str(), captured_right.as_str()],
            [captured_left.as_str(), captured_right.as_str()],
        ] {
            let fork = src.distribute(choice, arms).unwrap();
            add("payload-split", format!("{head}{fork}\n"));
        }
        let a = format!("{read}{call}{late}");
        let z = format!("{read}{call}{early}");
        let fork = src.distribute(choice, [&a, &z]).unwrap();
        add("payload-lift", format!("{head}{reads}{fork}\n"));
        add("payload-join", format!("{head}{read}{reads}{joined}{late}"));
        add("payload-join", format!("{head}{read}{joined}{reads}{late}"));
    }
}

#[test]
fn payload_reads_must_follow_the_last_possible_mutation() {
    let src = r#"
        #[derive(Copy)]
        struct State { a: u8, x: u8, saved: Option<u8> }
        #[derive(Copy)]
        enum Event { Idle, Hit(u8) }
        fn read(s: &State, n: u8) -> bool { s.a == n }
        fn exact(s: &mut State) -> Event {
            let n = match s.saved {
                Some(v) => v,
                None => { s.a = 7; 2u8 }
            };
            let ok = read(&s, n);
            s.x = 7;
            if ok { return Event::Hit(s.a); }
            Event::Idle
        }
        fn preview(t: &mut State) -> Event { 99 }
        fn main() {}
    "#;
    let check = |text: &str, split: [bool; 3], joined: [bool; 2]| {
        let checks = super::tests::check_schedules(text);
        let decisions = |family: &str| {
            checks
                .iter()
                .filter(|(f, _)| *f == family)
                .map(|(_, ok)| *ok)
                .collect::<Vec<_>>()
        };
        assert_eq!(decisions("payload-split"), split);
        assert_eq!(decisions("payload-join"), joined);
        assert_eq!(decisions("payload-lift"), [false]);
    };
    // The fill can change a. A read inside its arm still sees the new a.
    check(src, [true; 3], [false, true]);
    // Now only the read after the opaque producer can be used.
    check(
        &src.replace("read(s: &State", "read(s: &mut State")
            .replace("read(&s,", "read(&mut s,"),
        [false; 3],
        [false, true],
    );
    check(&src.replace("Hit(s.a)", "Hit(s.x)"), [false; 3], [false; 2]);
}
