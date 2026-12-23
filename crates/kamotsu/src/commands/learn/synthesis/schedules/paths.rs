//! Schedule reads on the two paths independently. Only the full-state
//! proof can establish that a read still sees the correct value.
pub(super) mod bridge;
pub(super) mod crossover;
pub(super) mod guarded;
pub(super) mod hinge;
pub(super) mod inverted;
pub(super) mod offset;
pub(super) mod paired;
pub(super) mod pivot;
pub(super) mod separate;
pub(super) mod shared;
pub(super) mod splice;
pub(super) mod staged;
pub(super) mod stride;
pub(super) mod weave;
pub(super) mod whole;

use super::continuations::{branch, join_point};
use super::{exit, payload, Block, ExprKind, Source, StmtKind};
use makoto_syntax::ast::Expr;

#[derive(Clone, Copy)]
enum At {
    Match,
    Before,
    After,
    Return,
}

#[derive(Default)]
struct Reads {
    shared: String,
    before: [String; 2],
    after: [String; 2],
    result: [String; 2],
}

#[derive(Clone, Copy)]
enum Write {
    InBranches,
    BeforeTest,
    AfterTest,
}

impl Write {
    fn finish(self, cond: &str, store: &str, yes: &str, miss: &str) -> String {
        match self {
            Self::InBranches => branch(cond, &format!("{store}{yes}"), &format!("{store}{miss}")),
            Self::AfterTest => format!(
                "let learn_test = {cond};\n{store}{}",
                branch("learn_test", yes, miss)
            ),
            Self::BeforeTest => format!("{store}{}", branch(cond, yes, miss)),
        }
    }
}

// Each selected projection belongs to a separate constructor argument.
// Work backwards so replacing a span cannot shift the next one.
fn capture(src: &Source<'_>, hit: &Expr, fields: &[(&Expr, [At; 2])]) -> Reads {
    capture_named(src, hit, fields, "learn_payload")
}

fn capture_named(src: &Source<'_>, hit: &Expr, fields: &[(&Expr, [At; 2])], prefix: &str) -> Reads {
    let mut reads = Reads {
        result: std::array::from_fn(|_| src.text(hit.span).to_owned()),
        ..Reads::default()
    };
    for (i, (expr, points)) in fields.iter().enumerate().rev() {
        let lo = (expr.span.lo - hit.span.lo) as usize;
        let hi = (expr.span.hi - hit.span.lo) as usize;
        for (arm, point) in points.iter().enumerate() {
            let local = if arm == 1
                && matches!(points[0], At::Match)
                && matches!(point, At::Before | At::After)
            {
                format!("learn_local{i}")
            } else {
                format!("{prefix}{i}")
            };
            let binding = format!("let {local} = {};\n", src.text(expr.span));
            match point {
                At::Match if arm == 0 => reads.shared.insert_str(0, &binding),
                At::Match => (),
                At::Before => reads.before[arm].insert_str(0, &binding),
                At::After => reads.after[arm].insert_str(0, &binding),
                At::Return => continue,
            }
            reads.result[arm].replace_range(lo..hi, &local);
        }
    }
    reads
}

pub(super) fn propose(src: &Source<'_>, b: &Block, add: &mut impl FnMut(&'static str, String)) {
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
    if fields.is_empty() {
        return;
    }
    let head = src.lines(base);
    let call = src.lines(std::slice::from_ref(produce));
    let store = src.lines(std::slice::from_ref(write));
    let cond = src.text(g.cond.span);
    let miss = src.tail(b);
    let mut emit = |family, selected: &[(&Expr, [At; 2])], guards: bool| {
        let reads = capture(src, hit, selected);
        // Pair a deferred assignment on one arm with the original order
        // on the other. Swap roles and bind the predicate in the second
        // schedule. Neither schedule changes the producer's arguments.
        for writes in [
            [Write::InBranches, Write::BeforeTest],
            [Write::BeforeTest, Write::AfterTest],
        ] {
            let mut arms = [String::new(), String::new()];
            for (i, arm) in arms.iter_mut().enumerate() {
                let yes = format!("return {};\n", reads.result[i]);
                let tail = writes[i].finish(cond, &store, &yes, &miss);
                *arm = format!("{read}{}{call}{}{tail}", reads.before[i], reads.after[i]);
            }
            let fork = src.distribute(choice, [&arms[0], &arms[1]]).unwrap();
            let path = format!("{}{fork}\n", reads.shared);
            add(family, format!("{head}{path}"));
            if !guards {
                continue;
            }
            if let Some((last, prior)) = base.split_last() {
                if let Some(guard) = exit(last) {
                    add("nest-paths", src.lines(prior) + &src.inverted(guard, &path));
                }
            }
            // Test a pure discriminant earlier. Guards that return must
            // bypass every effect in the original match arm. Do not move
            // a shared read earlier just to make it visible in both arms.
            if !reads.shared.is_empty() || !(1..=8).contains(&base.len()) {
                continue;
            }
            let StmtKind::Let(binding) = &choice.kind else {
                continue;
            };
            let ExprKind::Match(m) = &binding.init.kind else {
                continue;
            };
            if !matches!(m.scrutinee.kind, ExprKind::Field { .. } | ExprKind::Path(_)) {
                continue;
            }
            for n in 1..=base.len().min(2) {
                let (prior, moved) = base.split_at(base.len() - n);
                if !moved.iter().all(|s| exit(s).is_some()) {
                    break;
                }
                let split = src
                    .guarded_arms(
                        choice,
                        [Some(&arms[0]), Some(&arms[1])],
                        false,
                        &src.lines(moved),
                    )
                    .unwrap();
                add("guard-arms", format!("{}{split}\n", src.lines(prior)));
            }
        }
    };
    emit("split-paths", &[], true);
    for field in &fields {
        for points in [
            [Match; 2],
            [Before; 2],
            [Before, Return],
            [After, Return],
            [After; 2],
        ] {
            emit(
                "path-read",
                &[(field, points)],
                matches!(points, [Match, Match] | [Before, Before]),
            );
        }
        if let ExprKind::Binary { lhs, rhs, .. } = &field.kind {
            for part in [lhs, rhs] {
                for points in [[Match; 2], [Before; 2], [Before, Return], [After, Return]] {
                    emit("path-operand", &[(part, points)], false);
                }
            }
        }
    }
    if let [a, z] = fields.as_slice() {
        for left in [[Match; 2], [Before, Return], [Return, Before]] {
            for right in [[Before; 2], [Before, Return], [Return, Before], [After; 2]] {
                emit("path-pair", &[(a, left), (z, right)], false);
            }
        }
    }
}

#[test]
fn captures_observe_each_arm_and_the_final_assignment() {
    let src = r#"
        #[derive(Copy)]
        struct State { a: u8, b: u8, x: u8, saved: Option<u8> }
        #[derive(Copy)]
        enum Event { Idle, Hit(u8, u8) }
        fn read(s: &State, n: u8) -> bool { s.a == n }
        fn exact(s: &mut State) -> Event {
            if s.x == 6 { s.b = 3; return Event::Idle; }
            let n = match s.saved {
                Some(v) => v,
                None => { s.a = 7; 2u8 }
            };
            let ok = read(&s, n);
            s.x = 7;
            if ok { return Event::Hit(s.a ^ s.b, s.x); }
            Event::Idle
        }
        fn preview(t: &mut State) -> Event { 99 }
        fn main() {}
    "#;
    let checks = super::tests::check_schedules(src);
    let decisions = |family: &str| {
        checks
            .iter()
            .filter(|(f, _)| *f == family)
            .map(|(_, ok)| *ok)
            .collect::<Vec<_>>()
    };
    // Only lifting the left operand across the match misses the fill.
    let mut operands = [true; 16];
    operands[..2].fill(false);
    assert_eq!(decisions("path-operand"), operands);
    // Every paired capture reads x on at least one path before the write.
    let pairs = decisions("path-pair");
    assert!(!pairs.is_empty() && pairs.iter().all(|ok| !ok));
    // The early return must bypass the fill. A stale x is still rejected.
    let guards = decisions("guard-arms");
    assert_eq!(guards, [true, true, true, true, false, false]);
    let valid = super::tests::check_schedules(&src.replace("s.b, s.x", "s.b, s.b"));
    assert!(valid.contains(&("path-pair", true)));
    assert!(valid.contains(&("path-pair", false)));
    // A pre-match read of a may serve the first arm alone. Using it
    // in the fill arm as well would miss the assignment of 7.
    for family in ["operand-crossover", "nested-crossover"] {
        assert!(valid.contains(&(family, true)));
        assert!(valid.contains(&(family, false)));
    }
    // These schedules capture the second field only on the
    // fill path. That single stale read must disqualify the whole body.
    for family in ["peel-crossover", "share-miss", "arm-crossover"] {
        assert!(valid.contains(&(family, true)));
        assert!(!valid.contains(&(family, false)));
        assert!(checks.contains(&(family, false)));
        assert!(!checks.contains(&(family, true)));
    }
}
