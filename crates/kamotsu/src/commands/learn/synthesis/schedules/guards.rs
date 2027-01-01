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
