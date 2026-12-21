//! Combine one saved operand with an independently scheduled second
//! argument. The arms may consume different subsets of the saved reads.
use super::super::{block, exit, Block, ExprKind, Source, StmtKind};
use super::{capture, join_point, payload, At, Reads, Write};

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
    let (StmtKind::Let(output), StmtKind::Assign(_), Some(g), Some(miss)) =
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
    let StmtKind::Let(binding) = &choice.kind else {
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
    let no = src.tail(b);
    let mut emit = |family, body: String| {
        add(family, format!("{head}{body}"));
        if let Some((last, prior)) = base.split_last() {
            if let Some(guard) = exit(last) {
                add(
                    "nested-crossover",
                    src.lines(prior) + &src.inverted(guard, &body),
                );
            }
        }
    };

    let forks = |reads: &Reads| {
        let start = [0, 1].map(|i| format!("{read}{}{call}", reads.before[i]));
        let yes = [0, 1].map(|i| format!("return {};\n", reads.result[i]));
        [
            [InBranches, AfterTest],
            [InBranches, BeforeTest],
            [BeforeTest, AfterTest],
        ]
        .map(|writes| {
            let arms =
                [0, 1].map(|i| start[i].clone() + &writes[i].finish(cond, &store, &yes[i], &no));
            let fork = src.distribute(choice, [&arms[0], &arms[1]]).unwrap();
            format!("{}{fork}\n", reads.shared)
        })
    };

    // Keep the shared operand live in both arms, or use it only on
    // the first path and read the original expression on the second.
    for operand in [lhs, rhs] {
        for uses in [[Match, Return], [Match; 2]] {
            for other in [[Return, Before], [Before; 2], [Return; 2]] {
                let reads = capture(src, hit, &[(operand, uses), (second, other)]);
                for body in forks(&reads) {
                    emit("operand-crossover", body);
                }
            }
        }

        // Let one arm finish inside the match, with a straight-line
        // continuation receiving the other arm's original value.
        let reads = capture(
            src,
            hit,
            &[(operand, [Match, Return]), (second, [Return, Before])],
        );
        let start = [0, 1].map(|i| format!("{read}{}{call}", reads.before[i]));
        let yes = [0, 1].map(|i| format!("return {};\n", reads.result[i]));
        let writes = [InBranches, AfterTest];
        let arms = [0, 1].map(|i| start[i].clone() + &writes[i].finish(cond, &store, &yes[i], &no));
        for i in 0..2 {
            let mut suffix = [None; 2];
            suffix[i] = Some(arms[i].as_str());
            let fork = src.rewrite_arms(choice, suffix).unwrap();
            emit(
                "peel-crossover",
                format!(
                    "{}let {} = {fork};\n{}",
                    reads.shared,
                    binding.name.name,
                    arms[1 - i]
                ),
            );
        }

        // Share only the fallthrough result. Both arms commit locally,
        // including the first arm when it returns a successful result.
        if matches!(miss.kind, ExprKind::Path(_)) {
            let left = format!(
                "{}if {cond} {}\n{store}",
                start[0],
                block(&format!("{store}{}", yes[0]))
            );
            let right = format!(
                "{}let learn_test = {cond};\n{store}if learn_test {}\n",
                start[1],
                block(&yes[1])
            );
            let fork = src.distribute(choice, [&left, &right]).unwrap();
            emit("share-miss", format!("{}{fork}\n{no}", reads.shared));
        }
    }

    // Keep each saved value local to its own path. In particular, the
    // second arm never needs to keep the first operand live across a call.
    for operand in [lhs, rhs] {
        let reads = capture(
            src,
            hit,
            &[(operand, [Before, Return]), (second, [Return, Before])],
        );
        for body in forks(&reads) {
            emit("arm-crossover", body);
        }
    }
}
