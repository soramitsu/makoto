//! Keep one complete constructor argument live across the match and
//! vary when each arm reads the next one. Never inspect either callee.
use super::super::continuations::snapshot_field;
use super::super::{exit, Block, ExprKind, Source, StmtKind};
use super::{branch, capture, join_point, payload, At, Write};

pub(in super::super) fn propose(
    src: &Source<'_>,
    b: &Block,
    add: &mut impl FnMut(&'static str, String),
) {
    use At::*;
    use Write::*;
    let [prefix @ .., produce, write, test] = b.stmts.as_slice() else {
        return;
    };
    let (StmtKind::Let(output), StmtKind::Assign(_), Some(g), Some(_)) =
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
    let StmtKind::Let(input) = &choice.kind else {
        return;
    };
    let Some((copy, guard)) = snapshot_field(src, &g.cond) else {
        return;
    };
    let Some((hit, fields)) = payload::fields(g, &output.name.name) else {
        return;
    };
    let [first, second] = fields.as_slice() else {
        return;
    };
    let head = src.lines(base);
    let selected = src.lines(std::slice::from_ref(choice));
    let call = src.lines(std::slice::from_ref(produce));
    let store = src.lines(std::slice::from_ref(write));
    let miss = src.tail(b);
    let original = src.text(g.cond.span);
    let value = &output.name.name;
    let key = &input.name.name;

    // Finishing in one arm lets the other keep the original binding.
    // A match-wide copy used by the first arm need not be used by the
    // second, which can read the field again after its own effects.
    for points in [
        [Match, Return],
        [Match, Before],
        [Match, After],
        [Before, Return],
        [Return, Before],
        [After, Return],
        [Return, After],
        [Before, After],
        [After, Before],
    ] {
        let reads = capture(src, hit, &[(first, [Match; 2]), (second, points)]);
        let shared = &reads.shared;
        let suffix = |i: usize, commit: Write, saved: bool| {
            let (save, predicate) = if saved {
                (copy.as_str(), guard.as_str())
            } else {
                ("", original)
            };
            let yes = format!("return {};\n", reads.result[i]);
            let end = commit.finish(predicate, &store, &yes, &miss);
            format!(
                "{read}{}{save}{call}{}{end}",
                reads.before[i], reads.after[i]
            )
        };
        let first_path = suffix(0, BeforeTest, true);
        let other = suffix(1, BeforeTest, true);
        let bound = suffix(1, AfterTest, true);
        let borrowed = suffix(1, BeforeTest, false);
        let deferred = suffix(0, InBranches, true);
        for arms in [
            [&first_path, &other],
            [&first_path, &bound],
            [&first_path, &borrowed],
            [&deferred, &other],
        ] {
            for i in 0..2 {
                let mut tails = [None; 2];
                tails[i] = Some(arms[i].as_str());
                let fork = src.rewrite_arms(choice, tails).unwrap();
                add(
                    "whole-peel",
                    format!("{head}{shared}let {key} = {fork};\n{}", arms[1 - i]),
                );
            }
        }

        // Carry the producer result instead of the match input. The
        // intervening read now crosses the match and must be rechecked.
        let local = format!(
            "{}{copy}{call}{}{}",
            reads.before[0],
            reads.after[0],
            BeforeTest.finish(
                &guard,
                &store,
                &format!("return {};\n", reads.result[0]),
                &miss
            )
        );
        // Only the producer result escapes the second arm. Its early
        // binding would be out of scope at the shared return, so try
        // the corresponding read on the live exit instead.
        let expr = src.text(output.init.span);
        let fork = src.distribute(choice, [&local, expr]).unwrap();
        let on_hit = &reads.before[1];
        let yes = format!("{on_hit}return {};\n", reads.result[1]);
        for commit in [BeforeTest, AfterTest] {
            let end = commit.finish(&guard, &store, &yes, &miss);
            add(
                "whole-yield",
                format!(
                    "{head}{shared}{read}let {value} = {fork};\n{copy}{}{end}",
                    reads.after[1]
                ),
            );
        }
    }

    // Both arms can also rejoin. Place the second capture after the
    // call, after testing, after committing, or only on the live exit.
    let reads = capture(src, hit, &[(first, [Match; 2]), (second, [After; 2])]);
    let shared = &reads.shared;
    let late = &reads.after[0];
    let yes = format!("return {};\n", reads.result[0]);
    for start in [
        format!("{selected}{read}{copy}{call}"),
        format!("{selected}{read}{call}{copy}"),
        format!("{read}{copy}let {value} = {join};\n"),
        format!("{read}let {value} = {join};\n{copy}"),
    ] {
        for slot in 0..4 {
            let mut sites = [""; 4];
            sites[slot] = late;
            let [after_call, after_test, after_write, on_hit] = sites;
            let end = branch("learn_test", &format!("{on_hit}{yes}"), &miss);
            add("whole-join", format!("{head}{shared}{start}{after_call}let learn_test = {guard};\n{after_test}{store}{after_write}{end}"));
        }
    }
    // Local exits can consume the saved expression only on the first
    // path. Keep the fallback independent, including its predicate input.
    let Some((last, prior)) = base.split_last() else {
        return;
    };
    let (Some(gate), ExprKind::Match(m)) = (exit(last), &input.init.kind) else {
        return;
    };
    let mut place = &m.scrutinee.kind;
    while let ExprKind::Field { base, .. } = place {
        place = &base.kind;
    }
    if !matches!(place, ExprKind::Path(_)) {
        return;
    }
    let prior = src.lines(prior);
    let stop = src.lines(std::slice::from_ref(last));
    let finish = |local: &str, fallback: &str, headers: [&str; 2]| {
        let fork = src
            .scheduled_arms(choice, [Some(local), None], false, headers, None)
            .unwrap();
        format!("let {key} = {fork};\n{fallback}")
    };
    let direct = format!("return {};\n", src.text(hit.span));
    let cold = [
        format!(
            "{read}{call}{}",
            AfterTest.finish(original, &store, &direct, &miss)
        ),
        format!(
            "{read}{call}{copy}{}",
            BeforeTest.finish(&guard, &store, &direct, &miss)
        ),
    ];
    for second_at in [Match, Return] {
        let saved = capture(
            src,
            hit,
            &[(first, [Match, Return]), (second, [second_at, Return])],
        );
        let early = saved.shared.as_str();
        let success = format!("return {};\n", saved.result[0]);
        let ends = [
            BeforeTest.finish(&guard, &store, &success, &miss),
            format!(
                "{store}if !({guard}) {}\n{success}",
                super::super::block(&miss)
            ),
            format!(
                "let learn_test = {guard};\n{store}{}",
                branch("!learn_test", &miss, &success)
            ),
        ];
        for end in ends {
            let hot = format!("{read}{copy}{call}{end}");
            let preloaded = format!("{read}{call}{end}");
            for other in &cold {
                // Leave the guard outside the match. Try an early save
                // shared across the branch or live only in the first arm.
                let local = finish(&hot, other, [early, ""]);
                add("whole-local", format!("{head}{local}"));
                add("whole-local", prior.clone() + &src.inverted(gate, &local));
                let common = finish(&hot, other, [""; 2]);
                add("whole-local", format!("{prior}{early}{stop}{common}"));

                // Place the guard before every original arm effect. Cross
                // it with the saved expression, the predicate copy or both.
                for (header, body) in [
                    (format!("{stop}{early}"), &hot),
                    (format!("{early}{stop}"), &hot),
                    (format!("{copy}{stop}{early}"), &preloaded),
                    (format!("{early}{copy}{stop}"), &preloaded),
                ] {
                    let code = finish(body, other, [&header, &stop]);
                    add("whole-gate", format!("{prior}{code}"));
                }
                let arms = src
                    .scheduled_arms(
                        choice,
                        [Some(&hot), Some(other)],
                        false,
                        [&format!("{stop}{early}"), &stop],
                        None,
                    )
                    .unwrap();
                add("whole-fork", format!("{prior}{arms}\n"));
            }
        }
    }
}

#[test]
fn whole_captures_respect_branch_effects_and_the_final_store() {
    let src = r#"
        #[derive(Copy)]
        struct State { saved: Option<u8>, n: u8, x: u8, y: u8, z: u8, limit: u8 }
        #[derive(Copy)]
        enum Event { Idle, Hit(u8, u8, u8) }
        fn produce(s: &State, k: u8, n: u8) -> u8 { k ^ n }
        fn test(v: u8, limit: &u8) -> bool { v == limit }
        fn exact(s: &mut State) -> Event {
            if s.n == 0 { return Event::Idle; }
            if s.n == 1 { s.saved = None; return Event::Idle; }
            let k = match s.saved {
                Some(v) => v,
                None => { s.saved = Some(2u8); 2u8 }
            };
            let n = s.n;
            let p = produce(&s, k, n);
            s.n = n +% 1;
            if test(p, &s.limit) { return Event::Hit(p, s.x ^ s.y, s.z); }
            Event::Idle
        }
        fn preview(t: &mut State) -> Event { 99 }
        fn main() {}
    "#;
    let check = super::super::tests::check_schedules;
    let plain = check(src);
    let first = check(&src.replace("s.saved = Some", "s.x = 9; s.saved = Some"));
    for (family, count) in [("whole-local", 36), ("whole-gate", 48), ("whole-fork", 12)] {
        assert_eq!(
            plain.iter().filter(|p| **p == (family, true)).count(),
            count,
            "{family}"
        );
        // The fallback must read the post-fill expression, even when
        // the other arm's early capture lives across the entire match.
        assert_eq!(
            first.iter().filter(|p| **p == (family, true)).count(),
            count,
            "{family}"
        );
    }
    for (family, count) in [("whole-peel", 72), ("whole-yield", 18), ("whole-join", 16)] {
        assert_eq!(
            plain.iter().filter(|p| **p == (family, true)).count(),
            count,
            "{family}"
        );
        assert!(!plain.contains(&(family, false)));
        // The first expression is always shared. A change on the fill
        // path alone makes the original value stale on that path.
        assert!(first.contains(&(family, false)));
        assert!(!first.contains(&(family, true)));
    }
    let second = check(&src.replace("s.saved = Some", "s.z = 9; s.saved = Some"));
    // A second field saved for the first arm only is still sound.
    assert!(second.contains(&("whole-peel", true)));
    assert!(!second.contains(&("whole-peel", false)));
    let written = check(&src.replace("s.y, s.z", "s.y, s.n"));
    // Only captures after the store or within the taken exit survive.
    for ok in [true, false] {
        assert_eq!(
            written.iter().filter(|p| **p == ("whole-join", ok)).count(),
            8
        );
    }
}
