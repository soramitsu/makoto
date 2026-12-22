//! Move a read around a match arm's existing effects or stage a return
//! field at a later boundary. Leave the other arm's schedule intact.
use super::super::{continuations::snapshot_field, exit, Block, ExprKind, Source, StmtKind};
use super::{branch, capture, join_point, payload, At, Reads, Write};

pub(in super::super) enum Pass {
    Staged,
    Mixed,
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
    let (StmtKind::Let(output), StmtKind::Assign(_), Some(g), Some(_)) =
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
    let Some((hit, fields)) = payload::fields(g, &output.name.name) else {
        return;
    };
    let [first, second] = fields.as_slice() else {
        return;
    };
    let ExprKind::Binary { lhs, rhs, .. } = &first.kind else {
        return;
    };
    let head = src.lines(base);
    let call = src.lines(std::slice::from_ref(produce));
    let store = src.lines(std::slice::from_ref(write));
    let cond = src.text(g.cond.span);
    let miss = src.tail(b);
    let mut emit = |family, shared: &str, arms: [&str; 2], insert| {
        let Some(fork) = src.scheduled_arms(choice, arms.map(Some), false, [""; 2], insert) else {
            return;
        };
        let path = format!("{shared}{fork}\n");
        add(family, format!("{head}{path}"));
        if let Some((last, prior)) = base.split_last() {
            if let Some(guard) = exit(last) {
                add(family, src.lines(prior) + &src.inverted(guard, &path));
            }
        }
    };

    let resolved = |reads: &Reads| {
        [0, 1].map(|i| {
            let yes = format!("return {};\n", reads.result[i]);
            let finish = [Write::InBranches, Write::AfterTest][i].finish(cond, &store, &yes, &miss);
            format!("{read}{}{call}{}{finish}", reads.before[i], reads.after[i])
        })
    };
    // Decouple the operand's capture point on each path. A value
    // read above the match may be used on the first path alone.
    if matches!(pass, Pass::Mixed) {
        for operand in [lhs, rhs] {
            for points in [
                [Match, Before],
                [Match, After],
                [Before, After],
                [After, Before],
            ] {
                let reads = capture(src, hit, &[(operand, points)]);
                let arms = resolved(&reads);
                emit("mixed-operand", &reads.shared, [&arms[0], &arms[1]], None);
            }
        }
        return;
    }

    // A shared operand with a branch-local first write, or one
    // constructor field captured per arm with a pre-test first write.
    let patterns = || {
        [Some(lhs), Some(rhs), None].map(|operand| match operand {
            Some(part) => (capture(src, hit, &[(part, [Match; 2])]), Write::InBranches),
            None => (
                capture(src, hit, &[(second, [Before; 2])]),
                Write::BeforeTest,
            ),
        })
    };
    for (reads, commit) in patterns() {
        let yes = reads.result.map(|result| format!("return {result};\n"));
        let first = format!(
            "{}{call}{}",
            reads.before[0],
            commit.finish(cond, &store, &yes[0], &miss)
        );
        let start = format!("{}{call}", reads.before[1]);
        let last = start.clone() + &Write::AfterTest.finish(cond, &store, &yes[1], &miss);
        let left = read.clone() + &first;

        if !read.is_empty() {
            for shared in [read.clone() + &reads.shared, reads.shared.clone() + &read] {
                emit("lift-read", &shared, [&first, &last], None);
            }
            // Try the start of the second arm and the point just
            // after its first statement. A stale value must fail proof.
            for at in 0..2 {
                let slot = Some((1, at, read.as_str()));
                emit("arm-read", &reads.shared, [&left, &last], slot);
                if matches!(commit, Write::InBranches) {
                    let early =
                        start.clone() + &Write::BeforeTest.finish(cond, &store, &yes[1], &miss);
                    emit("arm-read", &reads.shared, [&left, &early], slot);
                }
            }
        }

        for (test, condition) in [
            (cond.to_owned(), "!learn_test"),
            (format!("!({cond})"), "learn_test"),
        ] {
            let reverse = branch(condition, &miss, &yes[1]);
            let right = format!("{read}{start}let learn_test = {test};\n{store}{reverse}");
            emit("reverse-test", &reads.shared, [&left, &right], None);
        }
    }

    // The other operand or the next constructor argument is needed
    // only in the successful return. Replace spans in source order.
    for (common, other) in [(lhs, rhs), (rhs, lhs)] {
        for late in [other.as_ref(), *second] {
            let mut fields = [(common.as_ref(), [Match; 2]), (late, [Return, After])];
            fields.sort_by_key(|(expr, _)| expr.span.lo);
            let reads = capture(src, hit, &fields);
            let yes = reads.result.map(|result| format!("return {result};\n"));
            let cached = Write::InBranches.finish(cond, &store, &yes[0], &miss);
            let left = format!("{read}{call}{cached}");
            for at in 0..4 {
                let mut slots = ["", "", "", ""];
                slots[at] = &reads.after[1];
                let [after_call, after_test, after_write, on_hit] = slots;
                let finish = branch("learn_test", &(on_hit.to_owned() + &yes[1]), &miss);
                let right = format!("{read}{call}{after_call}let learn_test = {cond};\n{after_test}{store}{after_write}{finish}");
                emit("late-return", &reads.shared, [&left, &right], None);
            }
        }
    }

    // Retain the first arm's branch-local write and the second arm's
    // bound predicate. Try just one saved field, local to either arm.
    for field in [lhs.as_ref(), rhs.as_ref(), *second] {
        for points in [
            [Before; 2],
            [After; 2],
            [Before, Return],
            [After, Return],
            [Return, Before],
            [Return, After],
        ] {
            let reads = capture(src, hit, &[(field, points)]);
            let arms = resolved(&reads);
            emit("local-return", "", [&arms[0], &arms[1]], None);
        }
    }

    // Snapshot one shared argument of the final predicate. Copying it
    // before the producer and copying it just after can differ when
    // the producer mutates its input. Admission checks the argument.
    if let Some((save, saved_cond)) = snapshot_field(src, &g.cond) {
        for (reads, commit) in patterns() {
            for selected in [[false, true], [true, false], [true; 2]] {
                for point in [Before, After] {
                    let arms = [0, 1].map(|i| {
                        let yes = format!("return {};\n", reads.result[i]);
                        let (before, after, test) = match (selected[i], point) {
                            (true, Before) => (save.as_str(), "", saved_cond.as_str()),
                            (true, _) => ("", save.as_str(), saved_cond.as_str()),
                            _ => ("", "", cond),
                        };
                        let finish =
                            [commit, Write::AfterTest][i].finish(test, &store, &yes, &miss);
                        format!("{read}{}{before}{call}{after}{finish}", reads.before[i])
                    });
                    emit("path-predicate", &reads.shared, [&arms[0], &arms[1]], None);
                }
            }
        }
    }
}

#[test]
fn read_must_follow_the_last_effect_on_its_path() {
    let src = r#"
        #[derive(Copy)]
        struct State { a: u8, b: u8, x: u8, saved: Option<u8> }
        #[derive(Copy)]
        enum Event { Idle, Hit(u8, u8) }
        fn read(s: &State, n: u8, x: u8) -> bool { n == x }
        fn exact(s: &mut State) -> Event {
            if s.x == 6 { return Event::Idle; }
            let n = match s.saved {
                Some(v) => v,
                None => { s.x = 7; 2u8 }
            };
            let x = s.x;
            let ok = read(&s, n, x);
            s.x = 3;
            if ok { return Event::Hit(s.a ^ s.b, s.x); }
            Event::Idle
        }
        fn preview(t: &mut State) -> Event { 99 }
        fn main() {}
    "#;
    let check = super::super::tests::check_schedules;
    let checks = check(src);
    // Moving x before the match always skips the assignment on None.
    assert!(checks.contains(&("lift-read", false)));
    assert!(!checks.contains(&("lift-read", true)));
    // Within the arm, only the later slot sees 7. In the return
    // payload, capturing x before the final assignment misses 3.
    for family in ["arm-read", "late-return", "reverse-test", "local-return"] {
        assert!(checks.contains(&(family, false)), "{family}");
        assert!(checks.contains(&(family, true)), "{family}");
    }
    let independent = check(&src.replace("s.x = 7;", "s.b = 7;"));
    assert!(independent.contains(&("lift-read", true)));
    let guarded = src
        .replace(
            "fn read(",
            "fn test(ok: bool, limit: &u8) -> bool { ok && limit == 3 } fn read(",
        )
        .replace("if ok {", "if test(ok, &s.a) {");
    assert!(check(&guarded).contains(&("path-predicate", true)));
    // An early snapshot of the assigned field changes a predicate
    // argument even if all writes still reach the same final state.
    let stale = check(&guarded.replace("test(ok, &s.a)", "test(ok, &s.x)"));
    assert!(stale.contains(&("path-predicate", false)));
    assert!(!stale.contains(&("path-predicate", true)));
}
