//! Keep a single producer, compute the pending update after it and
//! invert both exits. Only full-state admission can justify a moved read.
mod window;

use super::super::continuations::snapshot_field;
use super::super::{block, exit, Block, ExprKind, Source, StmtKind};
use super::{capture, capture_named, join_point, payload, At};
use makoto_syntax::ast::{AssignOp, PatternKind};

pub(in super::super) enum Pass {
    Original,
    Recombine,
    Window,
}

pub(in super::super) fn propose(
    src: &Source<'_>,
    b: &Block,
    pass: Pass,
    add: &mut impl FnMut(&'static str, String),
) {
    let [prefix @ .., produce, write, test] = b.stmts.as_slice() else {
        return;
    };
    let (StmtKind::Let(out), StmtKind::Assign(update), Some(test), Some(_)) =
        (&produce.kind, &write.kind, exit(test), &b.tail)
    else {
        return;
    };
    if !matches!(out.init.kind, ExprKind::Call(_))
        || update.op != AssignOp::Assign
        || !matches!(update.value.kind, ExprKind::Binary { .. })
    {
        return;
    }
    let Some((base, choice, read, _)) = join_point(src, prefix, out) else {
        return;
    };
    let (Some((last, prior)), StmtKind::Let(input)) = (base.split_last(), &choice.kind) else {
        return;
    };
    let (Some(stop), ExprKind::Match(m)) = (exit(last), &input.init.kind) else {
        return;
    };
    let Some((copy, guard)) = snapshot_field(src, &test.cond) else {
        return;
    };
    let Some((hit, fields)) = payload::fields(test, &out.name.name) else {
        return;
    };
    let Some(&first) = fields.first() else {
        return;
    };

    let head = src.lines(prior);
    let call = src.lines(std::slice::from_ref(produce));
    let next = format!("let learn_next = {};\n", src.text(update.value.span));
    let store = format!("{} = learn_next;\n", src.text(update.place.span));
    let miss = src.tail(b);
    let leave = block(&miss);
    let commit_miss = block(&format!("{store}{miss}"));
    let saved = capture(src, hit, &[(first, [At::Match; 2])]);
    let early = &saved.shared;
    let yes = format!("return {};\n", saved.result[0]);
    let direct = src.text(test.cond.span);

    // Compare testing after the store with binding the test on either
    // side of the pending value, or committing separately at both exits.
    let ends = |cond: &str, next: &str, yes: &str| {
        let bind = format!("let learn_test = {cond};\n");
        let bound = format!("{store}if !learn_test {leave}\n{yes}");
        [
            format!("{next}{store}if !({cond}) {leave}\n{yes}"),
            format!("{next}{bind}{bound}"),
            format!("{bind}{next}{bound}"),
            format!("{next}if !({cond}) {commit_miss}\n{store}{yes}"),
        ]
    };
    let copied = ends(&guard, &next, &yes);
    let borrowed = ends(direct, &next, &yes);
    for reverse in [false, true] {
        if reverse
            && m.arms
                .iter()
                .any(|a| matches!(a.pattern.kind, PatternKind::Wildcard))
        {
            continue;
        }
        let select = if reverse {
            let arms = src.ordered_arms(choice, [None; 2], true).unwrap();
            format!("let {} = {arms};\n", input.name.name)
        } else {
            src.lines(std::slice::from_ref(choice))
        };
        if matches!(pass, Pass::Window) {
            // Only a plain discriminant may move before the early exit.
            let mut place = &m.scrutinee.kind;
            while let ExprKind::Field { base, .. } = place {
                place = &base.kind;
            }
            let guarded = if matches!(place, ExprKind::Path(_)) {
                let check = src.lines(std::slice::from_ref(last));
                src.guarded_arms(choice, [None; 2], reverse, &check)
                    .map(|arms| format!("let {} = {arms};\n", input.name.name))
            } else {
                None
            };
            let inputs = window::Window {
                select: &select,
                guarded: guarded.as_deref(),
                read: &read,
                copy: &copy,
                call: &call,
                next: &next,
                guard: &guard,
                direct,
            };
            window::propose(src, hit, &fields, inputs, ends, |family, body, guarded| {
                let rest = if guarded {
                    body
                } else {
                    src.inverted(stop, &body)
                };
                add(family, head.clone() + &rest);
            });
            continue;
        }
        if matches!(pass, Pass::Recombine) {
            let ExprKind::Binary { lhs, rhs, .. } = &first.kind else {
                return;
            };
            let mut emit = |family, before: &str, body: String| {
                add(family, head.clone() + before + &src.inverted(stop, &body))
            };
            // Lift a whole value or just one of its reads over the last
            // early exit. An invalidated read must fail full-state proof.
            let mut lift = |before: &str, inside: &str, result: &str| {
                for (start, cond) in [
                    (
                        format!("{inside}{select}{read}{copy}{call}"),
                        guard.as_str(),
                    ),
                    (format!("{inside}{select}{read}{call}"), direct),
                ] {
                    for end in [
                        format!("{next}{store}if !({cond}) {leave}"),
                        format!("{next}let learn_test = {cond};\n{store}if !learn_test {leave}"),
                        format!("let learn_test = {cond};\n{next}{store}if !learn_test {leave}"),
                        format!("{next}if !({cond}) {commit_miss}\n{store}"),
                    ] {
                        emit(
                            "lift-result",
                            before,
                            format!("{start}{end}\nreturn {result};\n"),
                        );
                    }
                }
            };
            lift(early, "", &saved.result[0]);
            let across = [At::Match; 2];
            let late = [At::After; 2];
            for [left, right] in [[across, late], [late, across]] {
                let reads = capture(src, hit, &[(lhs, left), (rhs, right)]);
                lift(&reads.shared, &reads.after[0], &reads.result[0]);
                lift(
                    &format!("{}{}", reads.shared, reads.after[0]),
                    "",
                    &reads.result[0],
                );
            }

            // Bind the operands in either order. Keep their source order
            // in the calculation, whose position is independent of both
            // reads. No use can precede the second binding.
            for [left, right] in [[across, late], [late, across]] {
                let parts =
                    capture_named(src, first, &[(lhs, left), (rhs, right)], "learn_operand");
                let a = &parts.shared;
                let b = &parts.after[0];
                let calc = format!("let learn_payload0 = {};\n", parts.result[0]);
                for split in [false, true] {
                    let (before, after) = if split {
                        ("", b.as_str())
                    } else {
                        (b.as_str(), "")
                    };
                    for bind in [false, true] {
                        let (predicate, branch) = if bind {
                            (
                                format!("let learn_test = {guard};\n"),
                                format!("if !learn_test {leave}"),
                            )
                        } else {
                            (String::new(), format!("if !({guard}) {leave}"))
                        };
                        for pos in usize::from(split)..9 {
                            if !bind && pos == 6 {
                                continue;
                            }
                            let mut slots = [""; 9];
                            slots[pos] = &calc;
                            let [pre, joined, input, copied, produced, pending, tested, committed, success] =
                                slots;
                            let start = format!("{a}{before}{pre}{select}{after}{joined}{read}{input}{copy}{copied}{call}{produced}");
                            let end = format!("{next}{pending}{predicate}{tested}{store}{committed}{branch}\n{success}{yes}");
                            emit("recombine-result", "", start + &end);
                        }
                    }
                }
            }
            continue;
        }
        let mut emit =
            |family, body: String| add(family, head.clone() + &src.inverted(stop, &body));
        // Vary which inputs have to stay live across the match. The
        // borrowed predicate observes the state at the actual test.
        for (start, tails) in [
            (format!("{early}{select}{read}{copy}{call}"), &copied),
            (format!("{early}{select}{copy}{read}{call}"), &copied),
            (format!("{early}{copy}{select}{read}{call}"), &copied),
            (format!("{early}{read}{select}{copy}{call}"), &copied),
            (format!("{read}{early}{select}{copy}{call}"), &copied),
            (format!("{early}{select}{read}{call}{copy}"), &copied),
            (format!("{early}{select}{read}{call}"), &borrowed),
            (format!("{read}{early}{select}{call}"), &borrowed),
        ] {
            for end in tails {
                emit("inverted-input", format!("{start}{end}"));
            }
        }

        // Split the lifetime of two captures. The late one can be
        // another constructor field or one operand of the first field.
        // Keep replacements in source order even if the RHS moves first.
        let mut stagger = |family, captures: super::Reads| {
            let early = captures.shared;
            let late = &captures.after[0];
            let result = &captures.result[0];
            for position in 0..7 {
                let mut slots = [""; 7];
                slots[position] = late;
                let [pre, joined, input, produced, pending, committed, success] = slots;
                let start = format!("{early}{pre}{select}{joined}{read}{input}{copy}{call}{produced}{next}{pending}");
                let yes = format!("{success}return {result};\n");
                emit(
                    family,
                    format!("{start}{store}{committed}if !({guard}) {leave}\n{yes}"),
                );
                emit(family, format!("{start}let learn_test = {guard};\n{store}{committed}if !learn_test {leave}\n{yes}"));
            }
        };
        let across = [At::Match; 2];
        let late = [At::After; 2];
        if let Some(&second) = fields.get(1) {
            stagger(
                "inverted-field",
                capture(src, hit, &[(first, across), (second, late)]),
            );
        }
        if let ExprKind::Binary { lhs, rhs, .. } = &first.kind {
            for [left, right] in [[across, late], [late, across]] {
                stagger(
                    "inverted-operand",
                    capture(src, hit, &[(lhs, left), (rhs, right)]),
                );
            }
        }

        // Rejoin at the producer result. The original intervening read
        // must now cross both arm preambles, including any fill effects.
        let expr = src.text(out.init.span);
        let joined = src.ordered_arms(choice, [Some(expr); 2], reverse).unwrap();
        let bind = format!("let {} = {joined};\n", out.name.name);
        for (start, tails) in [
            (format!("{early}{read}{copy}{bind}"), &copied),
            (format!("{read}{early}{bind}{copy}"), &copied),
            (format!("{early}{read}{bind}"), &borrowed),
        ] {
            for end in tails {
                emit("inverted-join", format!("{start}{end}"));
            }
        }
    }
}
