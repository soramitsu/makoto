//! Hold one arm's two result reads fixed while changing the other arm.
//! The extra field can cross the producer independently of the operand.
//! Only the proof may establish that those reads are still current.
use super::super::{exit, Block, ExprKind, Source, StmtKind};
use super::{branch, capture, capture_named, join_point, payload, At, Write};

pub(in super::super) enum Pass {
    Cached,
    Fill,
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
    let Some((hit, fields)) = payload::fields(g, &out.name.name) else {
        return;
    };
    let [field, extra] = fields.as_slice() else {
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
    let ret = |value: &str| format!("return {value};\n");
    let finish = |value: &str| Write::InBranches.finish(cond, &store, &ret(value), &miss);

    for early in [0, 1] {
        for local in [1 - early, early] {
            for second in [After, Return] {
                if matches!(pass, Pass::Fill) && (early == local || matches!(second, Return)) {
                    continue;
                }
                // One operand crosses the match. The second arm takes
                // its own copy, possibly of that same operand.
                let mut points = [[After, Return]; 2];
                points[early][0] = Match;
                points[local][1] = Before;
                let operands = |p: [[At; 2]; 2]| [(lhs.as_ref(), p[0]), (rhs.as_ref(), p[1])];
                let staged = |p, pos| {
                    let [a, b] = operands(p);
                    capture(src, hit, &[a, b, (extra, [pos, second])])
                };
                let pair = staged(points, Before);
                let save = &pair.shared;
                let fill = &pair.before[1];
                let second_arm = |values: &super::Reads| {
                    let tail =
                        Write::AfterTest.finish(cond, &store, &ret(&values.result[1]), &miss);
                    format!("{read}{call}{}{tail}", values.after[1])
                };
                let right = second_arm(&pair);
                let mut schedule =
                    |family, shared: &str, left: &str, pre: &str, mid: &str, right: &str| {
                        let Some(fork) = src.scheduled_arms(
                            choice,
                            [Some(left), Some(right)],
                            false,
                            ["", pre],
                            Some((1, 1, mid)),
                        ) else {
                            return;
                        };
                        let body = format!("{shared}{fork}\n");
                        add(family, format!("{head}{body}"));
                        if let Some((last, prior)) = base.split_last() {
                            if let Some(guard) = exit(last) {
                                add(family, src.lines(prior) + &src.inverted(guard, &body));
                            }
                        }
                    };

                // Keep the first arm's operand and extra field together
                // after the call. Vary the other arm around its first effect.
                let other = &pair.after[0];
                let tag = &pair.before[0];
                let end = finish(&pair.result[0]);
                let left = format!("{read}{call}{other}{tag}{end}");
                if matches!(pass, Pass::Fill) {
                    // Each read may cross the second arm's first effect.
                    // If both are on the same side, try either order.
                    let load = &pair.after[1];
                    let tail = Write::AfterTest.finish(cond, &store, &ret(&pair.result[1]), &miss);
                    let rest = format!("{read}{call}{tail}");
                    let forward = format!("{fill}{load}");
                    let reverse = format!("{load}{fill}");
                    for (pre, mid) in [
                        (fill.as_str(), load.as_str()),
                        (load.as_str(), fill.as_str()),
                        (&forward, ""),
                        (&reverse, ""),
                        ("", &forward),
                        ("", &reverse),
                    ] {
                        schedule("split-fill", save, &left, pre, mid, &rest);
                    }
                    // Keep only the operand near the fill. Move the
                    // extra field before the call or after the predicate.
                    let exit = branch("learn_test", &ret(&pair.result[1]), &miss);
                    let late = format!("{read}{call}let learn_test = {cond};\n{load}{store}{exit}");
                    let early = format!("{read}{load}{call}{tail}");
                    for (pre, mid) in [(fill.as_str(), ""), ("", fill.as_str())] {
                        for arm in [&early, &late] {
                            schedule("fill-order", save, &left, pre, mid, arm);
                        }
                    }
                    continue;
                }
                let mut emit = |family, shared: &str, left: &str, before: bool, right: &str| {
                    let (pre, mid) = if before {
                        (fill.as_str(), "")
                    } else {
                        ("", fill.as_str())
                    };
                    schedule(family, shared, left, pre, mid, right);
                };
                for before in [false, true] {
                    emit("refill-field", save, &left, before, &right);
                }

                // Change the order of the two reads, then let the extra
                // field cross the call, the scalar binding and the match.
                // A pre-match field needs a separate name in the other arm.
                if matches!(second, After) {
                    let lifted = staged(points, Match);
                    for before in [false, true] {
                        for left in [
                            format!("{read}{call}{tag}{other}{end}"),
                            format!("{read}{tag}{call}{other}{end}"),
                            format!("{tag}{read}{call}{other}{end}"),
                        ] {
                            emit("advance-field", save, &left, before, &right);
                        }
                        emit(
                            "advance-field",
                            &lifted.shared,
                            &format!("{read}{call}{other}{end}"),
                            before,
                            &second_arm(&lifted),
                        );
                    }
                }

                // Leave the other operand until success. It can be read
                // either in the return after the write or as part of a
                // calculation immediately before it. Never reverse operands.
                points[1 - early][0] = Return;
                let late = staged(points, Before);
                let end = finish(&late.result[0]);
                let expr = capture(src, field, &operands(points));
                let result = capture_named(
                    src,
                    hit,
                    &[(field, [After; 2]), (extra, [Before; 2])],
                    "learn_arg",
                );
                let yes = format!(
                    "let learn_arg0 = {};\n{store}{}",
                    expr.result[0],
                    ret(&result.result[0])
                );
                let success = branch(cond, &yes, &format!("{store}{miss}"));
                for (family, tag, tail) in [
                    ("return-operand", tag, &end),
                    ("success-operand", &result.before[0], &success),
                ] {
                    for left in [
                        format!("{read}{call}{tag}{tail}"),
                        format!("{read}{tag}{call}{tail}"),
                        format!("{tag}{read}{call}{tail}"),
                    ] {
                        emit(family, save, &left, false, &right);
                    }
                }
            }
        }
    }
}

#[test]
fn saved_fields_and_operands_cross_different_writes() {
    let src = r#"
        #[derive(Copy)]
        struct State { n: u8, a: u8, b: u8, tag: u8, saved: Option<u8> }
        #[derive(Copy)]
        enum Event { Idle, Hit(u8, u8, u8) }
        fn produce(s: &State, k: u8, n: u8) -> u8 { k ^ n }
        fn test(v: u8) -> bool { v == 0 }
        fn exact(s: &mut State) -> Event {
            if s.n == 8 { return Event::Idle; }
            let k = match s.saved {
                Some(v) => v,
                None => { s.saved = Some(2u8); 2u8 }
            };
            let n = s.n;
            let out = produce(&s, k, n);
            s.n = n +% 1;
            if test(out) { return Event::Hit(out, s.a -% s.b, s.tag); }
            Event::Idle
        }
        fn preview(t: &mut State) -> Event { 99 }
        fn main() {}
    "#;
    let check = super::super::tests::check_schedules;
    let plain = check(src);
    let fill = check(&src.replace("s.saved =", "s.a = 6; s.saved ="));
    let extra = check(&src.replace("s.saved =", "s.tag = 6; s.saved ="));
    let cached = check(&src.replace("Some(v) => v,", "Some(v) => { s.tag = 7; v },"));
    let operand = check(&src.replace("s.n = n", "s.a = n"));
    let tag = check(&src.replace("s.n = n", "s.tag = n"));
    for family in [
        "refill-field",
        "split-fill",
        "fill-order",
        "advance-field",
        "return-operand",
        "success-operand",
    ] {
        // Subtraction makes swapping operands observable.
        assert!(plain.contains(&(family, true)), "{family}");
        assert!(!plain.contains(&(family, false)), "{family}");
        assert!(fill.contains(&(family, true)), "{family}");
        assert_eq!(
            fill.contains(&(family, false)),
            matches!(
                family,
                "refill-field" | "advance-field" | "split-fill" | "fill-order"
            ),
            "{family}"
        );
        assert!(extra.contains(&(family, true)), "{family}");
        assert_eq!(
            extra.contains(&(family, false)),
            family == "split-fill",
            "{family}"
        );
        // Only the pre-match copy can miss a first-arm update.
        assert!(cached.contains(&(family, true)), "{family}");
        assert_eq!(
            cached.contains(&(family, false)),
            family == "advance-field",
            "{family}"
        );
        // Only a read left at the return can see the new operand.
        // Computing it on success before committing is still too soon.
        assert!(operand.contains(&(family, false)), "{family}");
        assert_eq!(
            operand.contains(&(family, true)),
            family == "return-operand",
            "{family}"
        );
        // All variants save the extra field before the first arm's write.
        assert!(!tag.contains(&(family, true)), "{family}");
        assert!(tag.contains(&(family, false)), "{family}");
    }
}
