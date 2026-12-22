//! Combine a read before a match with a different one at the start of
//! its second arm. Each arm can shorten the saved operand's lifetime by
//! forming the binary result locally. Proof must justify every early read.
use super::super::continuations::snapshot_field;
use super::super::{block, exit, Block, ExprKind, Source, StmtKind};
use super::{branch, capture, capture_named, join_point, payload, At, Write};

pub(in super::super) enum Pass {
    Local,
    Boundary,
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
    let head = src.lines(base);
    let call = src.lines(std::slice::from_ref(produce));
    let store = src.lines(std::slice::from_ref(write));
    let cond = src.text(g.cond.span);
    let miss = src.tail(b);
    let arg = capture_named(src, hit, &[(field, [After; 2])], "learn_arg");
    let ret = format!("return {};\n", arg.result[0]);
    let ready = Write::InBranches.finish(cond, &store, &ret, &miss);
    let bound = Write::AfterTest.finish(cond, &store, &ret, &miss);

    for (early, late) in [(lhs, rhs), (rhs, lhs)] {
        let fresh = capture_named(src, hit, &[(late, [Return, Before])], "learn_local");
        let fill = &fresh.before[1];
        let hit2 = format!("return {};\n", fresh.result[1]);
        let end = Write::AfterTest.finish(cond, &store, &hit2, &miss);
        let second = format!("{read}{call}{end}");
        let expr = capture_named(src, field, &[(late, [Return, Before])], "learn_local");
        let combine = format!("let learn_arg0 = {};\n", expr.result[1]);
        for point in [After, Return] {
            // Capture in source order even when the right operand moves first.
            let plan = |target| {
                let a = (early.as_ref(), [Match, Return]);
                let z = (late.as_ref(), [point, Return]);
                let fields = if a.0.span.lo < z.0.span.lo {
                    [a, z]
                } else {
                    [z, a]
                };
                capture(src, target, &fields)
            };
            let pair = plan(hit);
            let save = &pair.shared;
            let load = &pair.after[0];
            let yes = format!("return {};\n", pair.result[0]);
            let done = Write::InBranches.finish(cond, &store, &yes, &miss);
            let first = format!("{read}{call}{load}{done}");
            let arms = |a: Option<&str>, z: &str, before: &str, at| {
                src.scheduled_arms(choice, [a, Some(z)], false, [""; 2], Some((1, at, before)))
            };
            if matches!(pass, Pass::Boundary) {
                // Keep the saved operand below both guards, then try
                // lifting it across the inner guard alone. No fill or
                // producer may execute on an early return.
                if let [prior @ .., outer, inner] = base {
                    if let (Some(a), Some(z), Some(fork)) = (
                        exit(outer),
                        exit(inner),
                        arms(Some(&first), &second, fill, 0),
                    ) {
                        let before = src.lines(prior);
                        let both = format!("{save}{fork}\n");
                        let normal = src.lines(std::slice::from_ref(inner)) + &both;
                        let nested = src.inverted(z, &both);
                        for body in [normal, nested] {
                            add("fill-guard", before.clone() + &src.inverted(a, &body));
                        }
                        let lifted = src.lines(&base[..base.len() - 1]) + save;
                        add(
                            "fill-guard",
                            lifted.clone() + &src.lines(std::slice::from_ref(inner)) + &fork + "\n",
                        );
                        add("fill-guard", lifted + &src.inverted(z, &fork));
                    }
                }
            }
            let mut emit = |family, body: String| {
                add(family, format!("{head}{body}"));
                if let Some((last, prior)) = base.split_last() {
                    if let Some(guard) = exit(last) {
                        add(family, src.lines(prior) + &src.inverted(guard, &body));
                    }
                }
            };

            if matches!(pass, Pass::Boundary) {
                // Retain the first arm's two commits. Try an independent
                // write placement or an early exit on the second arm.
                let prefix = format!("let learn_test = {cond};\n{store}");
                for tail in [
                    Write::InBranches.finish(cond, &store, &hit2, &miss),
                    Write::BeforeTest.finish(cond, &store, &hit2, &miss),
                    format!("{prefix}if !learn_test {}\n{hit2}", block(&miss)),
                    format!("{prefix}if learn_test {}\n{miss}", block(&hit2)),
                ] {
                    let z = format!("{read}{call}{tail}");
                    if let Some(fork) = arms(Some(&first), &z, fill, 0) {
                        emit("fill-commit", format!("{save}{fork}\n"));
                    }
                }
                continue;
            }

            // Finish the second arm locally, leaving a single live exit.
            let key = &input.name.name;
            let name = &out.name.name;
            let value = src.text(out.init.span);
            if let Some(fork) = arms(None, &second, fill, 0) {
                emit("fill-input", format!("{save}let {key} = {fork};\n{first}"));
            }
            if let Some(fork) = arms(Some(value), &second, fill, 0) {
                emit(
                    "fill-produced",
                    format!("{save}{read}let {name} = {fork};\n{load}{done}"),
                );
            }
            let mut split = |family, a: &str, z: &str, before: &str, at| {
                if let Some(fork) = arms(Some(a), z, before, at) {
                    emit(family, format!("{save}{fork}\n"));
                }
            };

            // Keep the first arm's read in place. The second arm can
            // move it together with the operand or just past its first effect.
            if !read.is_empty() {
                let rest = format!("{call}{end}");
                for both in [format!("{read}{fill}"), format!("{fill}{read}")] {
                    split("fill-read", &first, &rest, &both, 0);
                    split("fill-read", &first, &rest, &both, 1);
                }
            }

            // Only total field operations admitted by payload::fields.
            // Build from the selected operands, preserving their order.
            let calc = format!("let learn_arg0 = {};\n", plan(field).result[0]);
            let pre = format!("{read}{call}{load}");
            let inside = |body: &str| branch(cond, body, &format!("{store}{miss}"));
            for a in [
                format!("{pre}{calc}{ready}"),
                format!("{pre}{}", inside(&format!("{calc}{store}{ret}"))),
                format!("{pre}{}", inside(&format!("{store}{calc}{ret}"))),
            ] {
                split("first-result", &a, &second, fill, 0);
            }
            if load.is_empty() {
                let a = format!("{read}{calc}{call}{ready}");
                split("first-result", &a, &second, fill, 0);
            }
            for z in [
                format!("{combine}{read}{call}{bound}"),
                format!("{read}{call}{combine}{bound}"),
                format!(
                    "{read}{call}let learn_test = {cond};\n{combine}{store}{}",
                    branch("learn_test", &ret, &miss)
                ),
            ] {
                split("fill-result", &first, &z, fill, 0);
            }

            if let Some((copy, guard)) = snapshot_field(src, &g.cond) {
                let finish = Write::InBranches.finish(&guard, &store, &yes, &miss);
                for a in [
                    format!("{read}{copy}{call}{load}{finish}"),
                    format!("{pre}{copy}{finish}"),
                ] {
                    split("first-predicate", &a, &second, fill, 0);
                }
            }

            // Trade a branch-local write for a fallthrough on either side.
            let pass = format!("{store}{yes}");
            let fail = format!("{store}{miss}");
            for tail in [
                format!("if {cond} {}\n{fail}", block(&pass)),
                format!("if !({cond}) {}\n{pass}", block(&fail)),
                Write::AfterTest.finish(cond, &store, &yes, &miss),
            ] {
                split("fill-exit", &format!("{pre}{tail}"), &second, fill, 0);
            }
        }
    }
}

#[test]
fn early_operand_and_counter_have_independent_proof_obligations() {
    let src = r#"
        #[derive(Copy)]
        struct State { x: u8, a: u8, b: u8, limit: u8, saved: Option<u8> }
        #[derive(Copy)]
        enum Event { Idle, Hit(u8, u8) }
        fn produce(s: &State, n: u8, x: u8) -> u8 { n ^ x }
        fn test(v: u8, limit: &u8) -> bool { v == limit }
        fn exact(s: &mut State) -> Event {
            if s.x == 7 { return Event::Idle; }
            if s.x == 8 { return Event::Idle; }
            let n = match s.saved {
                Some(v) => v,
                None => { s.saved = Some(2u8); 2u8 }
            };
            let x = s.x;
            let out = produce(&s, n, x);
            s.x = x +% 1;
            if test(out, &s.limit) { return Event::Hit(out, s.a ^ s.b); }
            Event::Idle
        }
        fn preview(t: &mut State) -> Event { 99 }
        fn main() {}
    "#;
    let check = super::super::tests::check_schedules;
    let valid = check(src);
    for family in [
        "fill-input",
        "fill-produced",
        "fill-read",
        "first-result",
        "fill-result",
        "first-predicate",
        "fill-exit",
        "fill-guard",
        "fill-commit",
    ] {
        assert!(valid.contains(&(family, true)), "{family}");
        assert!(!valid.contains(&(family, false)), "{family}");
    }

    // Moving the read across this statement changes the opaque input.
    let filled = check(&src.replace("s.saved =", "s.x = 6; s.saved ="));
    assert!(filled.contains(&("fill-read", false)));
    assert!(filled.contains(&("fill-read", true)));
    assert!(!filled.contains(&("fill-input", false)));

    // Even when the final state matches, a precomputed payload can be stale.
    let written = check(&src.replace("s.x = x", "s.a = x"));
    assert!(written.contains(&("fill-result", false)));
    assert!(!written.contains(&("fill-result", true)));
    assert!(written.contains(&("first-result", false)));
    assert!(!written.contains(&("first-result", true)));
}
