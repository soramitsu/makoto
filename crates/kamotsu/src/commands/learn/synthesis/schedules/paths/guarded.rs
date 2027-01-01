//! Combine a guard at the match boundary with independent snapshots of
//! predicate and return inputs. Never inspect the producer or predicate.
use super::super::continuations::snapshot_field;
use super::super::{exit, Block, ExprKind, Source, StmtKind};
use super::{capture, join_point, payload, At, Write};

pub(in super::super) fn propose(
    src: &Source<'_>,
    b: &Block,
    add: &mut impl FnMut(&'static str, String),
) {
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
    let Some((last, prior)) = base.split_last() else {
        return;
    };
    let StmtKind::Let(binding) = &choice.kind else {
        return;
    };
    let ExprKind::Match(m) = &binding.init.kind else {
        return;
    };
    // Looking at the discriminant before an early return must not
    // speculate a call, an index or arithmetic.
    let mut place = &m.scrutinee.kind;
    while let ExprKind::Field { base, .. } = place {
        place = &base.kind;
    }
    if exit(last).is_none() || !matches!(place, ExprKind::Path(_)) {
        return;
    }
    let Some((snapshot, guard)) = snapshot_field(src, &g.cond) else {
        return;
    };
    let Some((hit, fields)) = payload::fields(g, &output.name.name) else {
        return;
    };
    let Some(&first) = fields.first() else {
        return;
    };

    let head = src.lines(prior);
    let stop = src.lines(std::slice::from_ref(last));
    let call = src.lines(std::slice::from_ref(produce));
    let store = src.lines(std::slice::from_ref(write));
    let miss = src.tail(b);
    let name = &binding.name.name;
    let fork = |ends: [Option<&str>; 2], checks: &str| {
        src.guarded_arms(choice, ends, false, checks).unwrap()
    };
    let joined = format!("let {name} = {};\n", fork([None; 2], &stop));
    let ordinary = src.lines(std::slice::from_ref(choice));

    // Keep the complete return expression or only one of its operands
    // live across the match. Only expressions approved by payload::fields
    // are eligible, and proof must still reject stale captures.
    let mut groups = vec![vec![first]];
    if let Some(&second) = fields.get(1) {
        groups.push(vec![second]);
        groups.push(vec![first, second]);
    }
    if let ExprKind::Binary { lhs, rhs, .. } = &first.kind {
        groups.push(vec![lhs]);
        groups.push(vec![rhs]);
    }
    for group in groups {
        let selected: Vec<_> = group.into_iter().map(|e| (e, [At::Match; 2])).collect();
        let reads = capture(src, hit, &selected);
        let early = &reads.shared;
        let yes = format!("return {};\n", reads.result[0]);
        for commit in [Write::BeforeTest, Write::AfterTest] {
            let tail = commit.finish(&guard, &store, &yes, &miss);
            // Vary which values cross the join. Keep all writes within
            // the original success path of the leading guard.
            for start in [
                format!("{early}{joined}{read}{snapshot}"),
                format!("{snapshot}{early}{joined}{read}"),
                format!("{early}{read}{joined}{snapshot}"),
                format!("{stop}{early}{snapshot}{ordinary}{read}"),
                format!("{stop}{early}{read}{ordinary}{snapshot}"),
            ] {
                add("guarded-capture", format!("{head}{start}{call}{tail}"));
            }
            let local = format!("{read}{snapshot}{call}{tail}");
            // Let one arm return both outcomes, leaving the other to
            // yield its binding to the original shared continuation.
            for (before, checks) in [("", stop.as_str()), (stop.as_str(), "")] {
                for i in 0..2 {
                    let mut ends = [None; 2];
                    ends[i] = Some(local.as_str());
                    let arms = fork(ends, checks);
                    add(
                        "peel-capture",
                        format!("{head}{before}{early}let {name} = {arms};\n{local}"),
                    );
                }
            }
            // Only one arm copies the predicate argument. The other
            // borrows it in its original position after the write.
            let borrowed = format!(
                "{read}{call}{}",
                Write::BeforeTest.finish(src.text(g.cond.span), &store, &yes, &miss)
            );
            for sides in [[&local, &borrowed], [&borrowed, &local]] {
                let arms = fork(sides.map(|s| Some(s.as_str())), &stop);
                add("guarded-borrow", format!("{head}{early}{arms}\n"));
            }
        }
    }
}
