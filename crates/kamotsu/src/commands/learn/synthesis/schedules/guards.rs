//! Branch on a plain match input before the last one or two early exits.
//! Duplicate those exits ahead of *all* arm work, including the preamble.
//! Only the entry syntax is available here. Every schedule still needs proof.
use super::continuations::{branch, join_point, snapshot_field};
use super::{block, exit, Block, ExprKind, Source, StmtKind};

pub(super) fn propose(src: &Source<'_>, b: &Block, add: &mut impl FnMut(&'static str, String)) {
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
    if !(1..=8).contains(&base.len()) || !base.iter().all(|s| exit(s).is_some()) {
        return;
    }
    let StmtKind::Let(binding) = &choice.kind else {
        return;
    };
    let ExprKind::Match(m) = &binding.init.kind else {
        return;
    };
    // Do not speculate a call, index or arithmetic in the scrutinee.
    let mut place = &m.scrutinee.kind;
    while let ExprKind::Field { base, .. } = place {
        place = &base.kind;
    }
    if !matches!(place, ExprKind::Path(_)) {
        return;
    }

    let mut layouts = vec![(base.len() - 1, src.lines(&base[base.len() - 1..]))];
    if let [before @ .., first, second] = base {
        layouts.push((before.len(), src.lines(&base[before.len()..])));
        // A short-circuit disjunction selects the cold path. Remember the
        // first condition so no path executes either condition twice.
        let a = exit(first).unwrap();
        let z = exit(second).unwrap();
        let cold = format!(
            "if learn_stop {}\n{}",
            block(&src.lines(&a.then_block.stmts)),
            src.lines(&z.then_block.stmts)
        );
        let fused = format!(
            "let learn_stop = {};\nif learn_stop || ({}) {}\n",
            src.text(a.cond.span),
            src.text(z.cond.span),
            block(&cold)
        );
        layouts.push((before.len(), fused));
    }

    let call = src.lines(std::slice::from_ref(produce));
    let store = src.lines(std::slice::from_ref(write));
    let yes = src.lines(&g.then_block.stmts);
    let no = src.tail(b);
    let cond = src.text(g.cond.span);
    let direct = read.clone() + &src.rest(b, prefix.len());
    let sunk = format!(
        "{read}{call}{}",
        branch(cond, &format!("{store}{yes}"), &format!("{store}{no}"))
    );
    let bound = format!(
        "{read}{call}let learn_test = {cond};\n{store}{}",
        branch("learn_test", &yes, &no)
    );
    let mut tails = vec![direct, sunk, bound];
    if let Some((capture, guard)) = snapshot_field(src, &g.cond) {
        tails.push(format!(
            "{read}{capture}{call}{store}{}",
            branch(&guard, &yes, &no)
        ));
    }

    let name = &binding.name.name;
    for (keep, guards) in layouts {
        let head = src.lines(&base[..keep]);
        let fork =
            |ends: [Option<&str>; 2]| src.guarded_arms(choice, ends, false, &guards).unwrap();
        let joined = fork([None; 2]);
        for (i, tail) in tails.iter().enumerate() {
            add(
                "arm-guard-join",
                format!("{head}let {name} = {joined};\n{tail}"),
            );
            if i == 0 {
                add(
                    "arm-guard-split",
                    format!("{head}{}\n", fork([Some(tail); 2])),
                );
            } else {
                for sides in [[tail, &tails[0]], [&tails[0], tail]] {
                    let split = fork(sides.map(|s| Some(s.as_str())));
                    add("arm-guard-split", format!("{head}{split}\n"));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_base::FileId;
    use makoto_syntax::{ast::ItemKind, parse_file, FileRole};

    const MOCK: &str = r#"fn exact(s: &mut State) -> u8 {
        if !s.ready { return 0u8; }
        if s.full { let cleared = reset(&mut s); return cleared; }
        let k = match s.key {
            Some(x) => x,
            None => { s.key = Some(2u8); 2u8 }
        };
        let prior_count = s.count;
        let value = produce(&s, k, prior_count);
        s.count = prior_count +% 1;
        if test(value, &s.limit) { return value; }
        prior_count
    }"#;

    fn variants(text: &str) -> Vec<String> {
        let (m, errors) = parse_file(FileId(0), FileRole::Impl, text);
        assert!(!errors.has_errors());
        let ItemKind::Fn(f) = &m.items[0].kind else {
            panic!()
        };
        let mut bodies = vec![];
        propose(&Source(text), f.body.as_ref().unwrap(), &mut |_, body| {
            bodies.push(body)
        });
        bodies
    }

    #[test]
    fn guards_precede_arm_work_even_when_fused() {
        let bodies = variants(MOCK);
        assert_eq!(bodies.len(), 33);
        assert!(bodies.iter().any(|s| s.contains("learn_stop ||")));
        for body in bodies {
            let fill = body.split_once("None =>").unwrap().1;
            assert!(fill.find("reset(").unwrap() < fill.find("s.key =").unwrap());
            assert_eq!(body.matches("s.full").count(), 2);
            let source = format!("fn preview(s: &mut State) -> u8 {}", block(&body));
            assert!(
                !parse_file(FileId(0), FileRole::Impl, &source)
                    .1
                    .has_errors(),
                "{body}"
            );
        }
    }

    #[test]
    fn arm_guards_preserve_early_effects_and_reject_a_stale_test() {
        use super::super::tests::check_schedules;
        let package = format!(
            r#"
            #[derive(Copy)]
            struct State {{ ready: bool, full: bool, key: Option<u8>, count: u8, limit: u8 }}
            fn reset(s: &mut State) -> u8 {{ s.key = None; 0 }}
            fn produce(s: &State, k: u8, n: u8) -> u8 {{ k ^ n }}
            fn test(v: u8, limit: &u8) -> bool {{ v == limit }}
            {MOCK}
            fn preview(t: &mut State) -> u8 {{ 99 }}
            fn main() {{}}
        "#
        );
        let pure = check_schedules(&package);
        // Sinking the update or copying the count early now changes the
        // input to the final predicate even with the same final count.
        let changed = check_schedules(&package.replace("&s.limit", "&s.count"));
        for family in ["arm-guard-join", "arm-guard-split"] {
            assert!(pure.contains(&(family, true)));
            assert!(!pure.contains(&(family, false)));
            assert!(changed.contains(&(family, false)));
            assert!(changed.contains(&(family, true)));
        }
    }

    #[test]
    fn composed_search_leaves_room_for_all_the_payload_arms() {
        use super::super::propose;
        // Include the binary expression, second captured field and two
        // entry guards together so the largest combinations are exercised.
        let text = MOCK.replace("return value;", "return Event::Hit(value, s.a ^ s.b, s.c);");
        let (m, errors) = parse_file(FileId(0), FileRole::Impl, &text);
        assert!(!errors.has_errors());
        let ItemKind::Fn(f) = &m.items[0].kind else {
            panic!()
        };
        let candidates = propose(&text, f, f);
        assert!(candidates.len() < super::super::super::MAX_ATTEMPTS);
        assert_eq!(
            candidates
                .iter()
                .filter(|(family, _)| *family == "payload-arm")
                .count(),
            18
        );
    }

    #[test]
    fn never_lift_effectful_match_input() {
        assert!(variants(&MOCK.replace("match s.key", "match fetch(&mut s)")).is_empty());
    }
}
