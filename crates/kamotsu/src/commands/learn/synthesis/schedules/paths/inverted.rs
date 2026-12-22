//! Keep a single producer, compute the pending update after it and
//! invert both exits. Only full-state admission can justify a moved read.
use super::super::continuations::snapshot_field;
use super::super::{block, exit, Block, ExprKind, Source, StmtKind};
use super::{capture, join_point, payload, At};
use makoto_syntax::ast::{AssignOp, PatternKind};

pub(in super::super) fn propose(
    src: &Source<'_>,
    b: &Block,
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
    let mut emit = |family, body: String| add(family, head.clone() + &src.inverted(stop, &body));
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
    let ends = |cond: &str| {
        let bind = format!("let learn_test = {cond};\n");
        let bound = format!("{store}if !learn_test {leave}\n{yes}");
        [
            format!("{next}{store}if !({cond}) {leave}\n{yes}"),
            format!("{next}{bind}{bound}"),
            format!("{bind}{next}{bound}"),
            format!("{next}if !({cond}) {commit_miss}\n{store}{yes}"),
        ]
    };
    let copied = ends(&guard);
    let borrowed = ends(direct);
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

#[test]
fn inverted_exits_require_current_reads_on_both_paths() {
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
    for family in [
        "inverted-input",
        "inverted-field",
        "inverted-operand",
        "inverted-join",
    ] {
        assert!(plain.contains(&(family, true)), "{family}");
        assert!(!plain.contains(&(family, false)), "{family}");
    }
    let fill = check_schedules(&src.replace("s.key = Some", "s.n = 9; s.key = Some"));
    assert!(fill.contains(&("inverted-input", true)));
    assert!(fill.contains(&("inverted-input", false)));
    assert!(!fill.contains(&("inverted-join", true)));
    assert!(fill.contains(&("inverted-join", false)));
    // Only a read after committing the update or on the success path
    // can provide the final value when the field is the destination.
    let written = check_schedules(&src.replace("s.y, s.z", "s.y, s.n"));
    assert_eq!(
        written
            .iter()
            .filter(|p| **p == ("inverted-field", true))
            .count(),
        8
    );
    let operand = check_schedules(&src.replace("s.x ^ s.y", "s.x ^ s.n"));
    assert_eq!(
        operand
            .iter()
            .filter(|p| **p == ("inverted-operand", true))
            .count(),
        8
    );
    let stale = check_schedules(&src.replace("&s.limit", "&s.n"));
    assert!(stale.contains(&("inverted-input", true)));
    assert!(stale.contains(&("inverted-input", false)));
    assert!(!stale.contains(&("inverted-field", true)));
}
