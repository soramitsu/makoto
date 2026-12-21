//! Hoist a complete return expression but leave one producer and one
//! continuation after the match. All moves are speculative until proved.
use super::super::continuations::snapshot_field;
use super::super::{block, exit, Block, ExprKind, Source, StmtKind};
use super::{branch, capture, join_point, payload, At, Write};
use makoto_syntax::ast::{AssignOp, PatternKind};

pub(in super::super) fn propose(
    src: &Source<'_>,
    b: &Block,
    add: &mut impl FnMut(&'static str, String),
) {
    let [prefix @ .., produce, write, test] = b.stmts.as_slice() else {
        return;
    };
    let (StmtKind::Let(output), StmtKind::Assign(update), Some(g), Some(miss)) =
        (&produce.kind, &write.kind, exit(test), &b.tail)
    else {
        return;
    };
    if !matches!(output.init.kind, ExprKind::Call(_)) {
        return;
    }
    let Some((base, choice, read, _)) = join_point(src, prefix, output) else {
        return;
    };
    let StmtKind::Let(input) = &choice.kind else {
        return;
    };
    let ExprKind::Match(m) = &input.init.kind else {
        return;
    };
    let Some((snapshot, guard)) = snapshot_field(src, &g.cond) else {
        return;
    };
    let Some((hit, fields)) = payload::fields(g, &output.name.name) else {
        return;
    };
    let Some(&first) = fields.first() else {
        return;
    };
    let saved = capture(src, hit, &[(first, [At::Match; 2])]);
    let early = &saved.shared;
    let value = &saved.result[0];
    let yes = format!("return {value};\n");
    let no = src.tail(b);
    let head = src.lines(base);
    let selected = src.lines(std::slice::from_ref(choice));
    let call = src.lines(std::slice::from_ref(produce));
    let store = src.lines(std::slice::from_ref(write));
    let original = src.text(g.cond.span);
    // Only the last ordering constructs the result before committing.
    // Other fields of the result may still depend on the final write.
    let exits = |test: &str, commit: &str| {
        let result = branch(test, value, src.text(miss.span));
        [
            Write::BeforeTest.finish(test, commit, &yes, &no),
            Write::AfterTest.finish(test, commit, &yes, &no),
            format!("{commit}if !({test}) {}\n{yes}", block(&no)),
            Write::InBranches.finish(test, commit, &yes, &no),
            format!(
                "let learn_result = {};\n{commit}return learn_result;\n",
                result.trim_end()
            ),
        ]
    };
    let copied = exits(&guard, &store);
    let borrowed = exits(original, &store);
    // Keep the predicate input in place, copy just before the producer,
    // or copy just after it. Keep the unselected return fields late.
    let schedules = |start: &str, family, add: &mut dyn FnMut(&'static str, String)| {
        for i in 0..copied.len() {
            add(
                family,
                format!("{start}{read}{snapshot}{call}{}", copied[i]),
            );
            add(family, format!("{start}{read}{call}{}", borrowed[i]));
            add(
                family,
                format!("{start}{read}{call}{snapshot}{}", copied[i]),
            );
        }
    };
    let entry = format!("{head}{early}{selected}");
    schedules(&entry, "shared-test", add);

    // Stage only the computation of the next value. Every path must
    // still commit it exactly where the chosen exit requires it.
    if update.op == AssignOp::Assign && matches!(update.value.kind, ExprKind::Binary { .. }) {
        let next = format!("let learn_next = {};\n", src.text(update.value.span));
        let commit = format!("{} = learn_next;\n", src.text(update.place.span));
        let tails = exits(&guard, &commit);
        for start in [
            format!("{early}{read}{next}{selected}{snapshot}{call}"),
            format!("{read}{next}{early}{selected}{snapshot}{call}"),
            format!("{early}{selected}{read}{next}{snapshot}{call}"),
            format!("{early}{selected}{read}{snapshot}{next}{call}"),
            format!("{early}{selected}{read}{snapshot}{call}{next}"),
        ] {
            for tail in &tails {
                let body = format!("{start}{tail}");
                add("shared-next", format!("{head}{body}"));
                if let Some((last, prior)) = base.split_last() {
                    if let Some(stop) = exit(last) {
                        add("shared-next", src.lines(prior) + &src.inverted(stop, &body));
                    }
                }
            }
        }
    }

    let Some((last, prior)) = base.split_last() else {
        return;
    };
    let Some(stop) = exit(last) else {
        return;
    };
    let before = src.lines(prior);
    let check = src.lines(std::slice::from_ref(last));
    schedules(
        &format!("{before}{early}{check}{selected}"),
        "shared-guard",
        add,
    );
    for tail in &copied {
        let rest = format!("{selected}{read}{snapshot}{call}{tail}");
        add(
            "shared-guard",
            format!("{before}{early}{}", src.inverted(stop, &rest)),
        );
        let inside = format!("{early}{rest}");
        add(
            "shared-guard",
            before.clone() + &src.inverted(stop, &inside),
        );
        // The preceding exit can short-circuit. Its condition must
        // execute once, and its own effects must remain on its path.
        if let Some((prev, earlier)) = prior.split_last() {
            if let Some(prev) = exit(prev) {
                let short = format!(
                    "if learn_stop {}\n{}",
                    block(&src.lines(&prev.then_block.stmts)),
                    src.lines(&stop.then_block.stmts)
                );
                let gate = format!(
                    "let learn_stop = {};\nif learn_stop || ({}) {}\n",
                    src.text(prev.cond.span),
                    src.text(stop.cond.span),
                    block(&short)
                );
                let top = src.lines(earlier);
                add("shared-guard", format!("{top}{gate}{inside}"));
                add("shared-guard", format!("{top}{early}{gate}{rest}"));
                add(
                    "shared-guard",
                    top + &src.inverted(prev, &src.inverted(stop, &inside)),
                );
            }
        }
    }

    // Moving a guard inside the match may evaluate its discriminant on
    // an early exit. Only speculate a plain place. Preserve arm effects.
    let mut place = &m.scrutinee.kind;
    while let ExprKind::Field { base, .. } = place {
        place = &base.kind;
    }
    if !matches!(place, ExprKind::Path(_)) {
        return;
    }
    for reverse in [false, true] {
        if reverse
            && m.arms
                .iter()
                .any(|a| matches!(a.pattern.kind, PatternKind::Wildcard))
        {
            continue;
        }
        let name = &input.name.name;
        let join = |checks| {
            let arms = src
                .guarded_arms(choice, [None; 2], reverse, checks)
                .unwrap();
            format!("let {name} = {arms};\n")
        };
        let crossed = join(&check);
        schedules(&format!("{before}{early}{crossed}"), "shared-order", add);
        if reverse {
            schedules(&format!("{head}{early}{}", join("")), "shared-order", add);
        }
        for tail in &copied {
            add(
                "shared-order",
                format!("{before}{early}{snapshot}{crossed}{read}{call}{tail}"),
            );
            if !read.is_empty() {
                add(
                    "shared-order",
                    format!("{before}{read}{early}{crossed}{snapshot}{call}{tail}"),
                );
            }
        }
    }
}

#[test]
fn shared_producer_respects_arm_effects_and_commits() {
    use super::super::tests::check_schedules;
    let src = r#"
        #[derive(Copy)]
        struct State { key: Option<u8>, n: u8, limit: u8, x: u8, y: u8, z: u8 }
        #[derive(Copy)]
        enum Event { Idle, Hit(u8, u8, u8) }
        fn produce(s: &State, k: u8, n: u8) -> u8 { k ^ n }
        fn check(p: u8, limit: &u8) -> bool { p == limit }
        fn exact(s: &mut State) -> Event {
            if s.n == 0 { s.key = None; return Event::Idle; }
            if s.n == 1 { s.x = 7; return Event::Idle; }
            let k = match s.key {
                Some(v) => v,
                None => { s.key = Some(2u8); 2u8 }
            };
            let n = s.n;
            let p = produce(&s, k, n);
            s.n = n +% 1;
            if check(p, &s.limit) { return Event::Hit(p, s.x ^ s.y, s.z); }
            Event::Idle
        }
        fn preview(t: &mut State) -> Event { 99 }
        fn main() {}
    "#;
    let plain = check_schedules(src);
    let fill = check_schedules(&src.replace("s.key = Some", "s.y = 9; s.key = Some"));
    let written = check_schedules(&src.replace("s.y, s.z", "s.y, s.n"));
    for family in ["shared-test", "shared-next", "shared-guard", "shared-order"] {
        assert!(plain.contains(&(family, true)), "{family}");
        assert!(!plain.contains(&(family, false)), "{family}");
        assert!(fill.contains(&(family, false)), "{family}");
        assert!(!fill.contains(&(family, true)), "{family}");
        for ok in [true, false] {
            assert!(written.contains(&(family, ok)), "{family}");
        }
    }
    // A direct predicate after the store may still observe the right
    // value. A predicate snapshot from before the write cannot.
    let stale = check_schedules(&src.replace("&s.limit", "&s.n"));
    assert!(stale.contains(&("shared-test", true)));
    assert!(stale.contains(&("shared-test", false)));
    assert!(!stale.contains(&("shared-next", true)));
}
