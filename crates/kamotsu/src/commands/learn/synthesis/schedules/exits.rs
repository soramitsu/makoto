//! Separate the point where both match arms have a producer result from
//! the point where they need to build a return value. Every variant keeps
//! the producer and predicate opaque. Only all-input replay can justify
//! moving the state write across the predicate or lifting a field read.
use super::continuations::{branch, join_point, snapshot_field};
use super::{block, exit, payload, Block, ExprKind, Source, StmtKind};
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
    let selected = src.lines(std::slice::from_ref(choice));
    let call = src.lines(std::slice::from_ref(produce));
    let store = src.lines(std::slice::from_ref(write));
    let yes = src.lines(&g.then_block.stmts);
    let no = src.tail(b);
    let cond = src.text(g.cond.span);
    let name = &output.name.name;
    let saved = snapshot_field(src, &g.cond);
    let direct = format!("{read}{call}{}", src.rest(b, prefix.len() + 1));

    // On one result the arm returns locally. Only the opposite path
    // carries the producer value through the join. If a write is delayed,
    // both the local return and the shared exit must still commit it.
    let reversible = !m
        .arms
        .iter()
        .any(|a| matches!(a.pattern.kind, PatternKind::Wildcard));
    for (capture, guard) in
        std::iter::once(("", cond)).chain(saved.iter().map(|(s, g)| (s.as_str(), g.as_str())))
    {
        for delayed in [false, true] {
            let (before, after) = if delayed {
                ("", store.as_str())
            } else {
                (store.as_str(), "")
            };
            let leave = block(&format!("{after}{no}"));
            let local = format!("{capture}{call}{before}if !({guard}) {leave}\n{name}");
            // One arm can still finish on *both* outcomes. Keep the input
            // read outside the match so it is available at the shared exit.
            let finish = format!(
                "{capture}{call}{before}{}",
                branch(guard, &format!("{after}{yes}"), &format!("{after}{no}"))
            );
            for sides in [[&local, &local], [&finish, &local], [&local, &finish]] {
                for reverse in [false, true] {
                    if reverse && !reversible {
                        continue;
                    }
                    let arms = src
                        .ordered_arms(choice, sides.map(|s| Some(s.as_str())), reverse)
                        .unwrap();
                    add(
                        if delayed {
                            "defer-hit-store"
                        } else {
                            "join-hit"
                        },
                        format!("{head}{read}let {name} = {arms};\n{after}{yes}"),
                    );
                }
            }
        }
    }

    let Some((snapshot, guard)) = saved else {
        return;
    };
    let joined = format!("let {name} = {join};\n");

    // Compute the next state independently of the copied predicate input.
    // The value can cross the match, the call, or neither. Delaying just
    // one arm's commit can change whether the compiler merges both arms.
    if update.op == AssignOp::Assign && matches!(update.value.kind, ExprKind::Binary { .. }) {
        let next = format!("let learn_next = {};\n", src.text(update.value.span));
        let commit = format!("{} = learn_next;\n", src.text(update.place.span));
        let tails = [
            format!("{commit}{}", branch(&guard, &yes, &no)),
            branch(&guard, &format!("{commit}{yes}"), &format!("{commit}{no}")),
            format!(
                "let learn_test = {guard};\n{commit}{}",
                branch("learn_test", &yes, &no)
            ),
        ];
        for tail in &tails {
            for start in [
                format!("{selected}{read}{next}{snapshot}{call}"),
                format!("{read}{next}{selected}{snapshot}{call}"),
                format!("{read}{next}{snapshot}{joined}"),
                format!("{read}{snapshot}{joined}{next}"),
            ] {
                add("stage-snapshot", format!("{head}{start}{tail}"));
            }
            let staged = format!("{read}{next}{snapshot}{call}{tail}");
            for sides in [[&staged, &direct], [&direct, &staged], [&staged, &staged]] {
                let arms = src.distribute(choice, sides.map(String::as_str)).unwrap();
                add("stage-arm", format!("{head}{arms}\n"));
            }
        }
    }

    // Copy a predicate argument and capture independent return fields in
    // different orders. Keep the original path available on either arm.
    for (reads, value) in payload::variants(src, g, name) {
        let hit = format!("return {value};\n");
        let early = format!("{store}{}", branch(&guard, &hit, &no));
        let late = branch(&guard, &format!("{store}{hit}"), &format!("{store}{no}"));
        for tail in [&early, &late] {
            for start in [
                format!("{selected}{read}{reads}{snapshot}{call}"),
                format!("{selected}{read}{snapshot}{reads}{call}"),
                format!("{reads}{selected}{read}{snapshot}{call}"),
                format!("{read}{snapshot}{reads}{joined}"),
            ] {
                add("payload-snapshot", format!("{head}{start}{tail}"));
            }
            let captured = format!("{read}{snapshot}{reads}{call}{tail}");
            for sides in [
                [&captured, &direct],
                [&direct, &captured],
                [&captured, &captured],
            ] {
                let split = src.distribute(choice, sides.map(String::as_str)).unwrap();
                add("payload-arm", format!("{head}{split}\n"));
            }
        }
    }
}

#[test]
fn only_independent_snapshots_and_commits_can_cross_the_test() {
    use super::tests::check_schedules;
    let src = r#"
        #[derive(Copy)]
        struct State { n: u8, limit: u8, key: Option<u8> }
        #[derive(Copy)]
        enum Event { Idle, Hit(u8, u8) }
        fn produce(s: &State, k: u8, n: u8) -> u8 { k ^ n }
        fn test(v: u8, limit: &u8) -> bool { v == limit }
        fn exact(s: &mut State) -> Event {
            let key = match s.key {
                Some(v) => v,
                None => { s.key = Some(2u8); 2u8 }
            };
            let n = s.n;
            let value = produce(&s, key, n);
            s.n = n +% 1;
            if test(value, &s.limit) { return Event::Hit(value, s.limit); }
            Event::Idle
        }
        fn preview(t: &mut State) -> Event { 99 }
        fn main() {}
    "#;
    let good = check_schedules(src);
    let stale = check_schedules(&src.replace("&s.limit", "&s.n"));
    for family in [
        "join-hit",
        "defer-hit-store",
        "stage-snapshot",
        "stage-arm",
        "payload-snapshot",
        "payload-arm",
    ] {
        assert!(good.contains(&(family, true)), "{family}");
        assert!(!good.contains(&(family, false)), "{family}");
        assert!(stale.contains(&(family, false)), "{family}");
    }
    // The direct test after the commit still sees the correct field.
    assert!(stale.contains(&("join-hit", true)));
    assert!(!stale.contains(&("defer-hit-store", true)));
    let payload = check_schedules(&src.replace("value, s.limit", "value, s.n"));
    for family in ["payload-snapshot", "payload-arm"] {
        assert!(payload.contains(&(family, false)), "{family}");
        assert!(!payload.contains(&(family, true)), "{family}");
    }
    let changed = check_schedules(&src.replace("s.key = Some", "s.n = 5; s.key = Some"));
    // Joining the hit carries n across the write in the fill arm. An
    // independent commit inside each arm can still use the correct n.
    assert!(changed.contains(&("join-hit", false)));
    assert!(changed.contains(&("stage-arm", true)));
    assert!(!changed.contains(&("stage-arm", false)));
}
