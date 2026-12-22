//! Compose schedules around an opaque producer, a write and a final guard.
//! Vary the point where two paths rejoin separately from the order of the
//! write, condition and result construction. Do not rely on disjoint fields:
//! the full-state checker decides whether each movement is legal.
use super::{block, exit, Block, ExprKind, Source, StmtKind};
use makoto_syntax::ast::{AssignOp, BorrowKind, Expr, LetStmt, Stmt};

pub(super) fn branch(cond: &str, yes: &str, no: &str) -> String {
    format!("if {cond} {} else {}\n", block(yes), block(no))
}

// Only replace the shared field argument. Other uses of the same name
// (including a later read of the same field) must stay in place.
pub(super) fn snapshot_field(src: &Source<'_>, condition: &Expr) -> Option<(String, String)> {
    let ExprKind::Call(predicate) = &condition.kind else {
        return None;
    };
    let arg = predicate.args.iter().find(|a| {
        a.borrow == Some(BorrowKind::Shared) && matches!(a.expr.kind, ExprKind::Field { .. })
    })?;
    let place = src.text(arg.expr.span);
    let mut guard = src.text(condition.span).to_owned();
    let offset = (arg.expr.span.lo - condition.span.lo) as usize;
    guard.replace_range(offset..offset + place.len(), "learn_input");
    Some((format!("let learn_input = {place};\n"), guard))
}

// Distribute through the call alone or through the entire suffix. An
// intervening read may have to move up to stay in scope at a shared exit.
pub(super) fn join_point<'a>(
    src: &Source<'_>,
    prefix: &'a [Stmt],
    output: &LetStmt,
) -> Option<(&'a [Stmt], &'a Stmt, String, String)> {
    if output.mutable.is_some() || output.ty.is_some() {
        return None;
    }
    let (base, choice, read) = match prefix {
        [base @ .., choice, s]
            if matches!(&s.kind, StmtKind::Let(l)
            if matches!(l.init.kind, ExprKind::Field { .. } | ExprKind::Path(_))) =>
        {
            (base, choice, src.lines(std::slice::from_ref(s)))
        }
        [base @ .., choice] => (base, choice, String::new()),
        [] => return None,
    };
    let join = src.distribute(choice, [src.text(output.init.span); 2])?;
    Some((base, choice, read, join))
}

pub(super) fn propose(src: &Source<'_>, b: &Block, add: &mut impl FnMut(&'static str, String)) {
    let [prefix @ .., produce, write, test] = b.stmts.as_slice() else {
        return;
    };
    let (StmtKind::Let(output), StmtKind::Assign(update), Some(g), Some(miss)) =
        (&produce.kind, &write.kind, exit(test), &b.tail)
    else {
        return;
    };
    if !matches!(output.init.kind, ExprKind::Call(_)) {
        return;
    }
    let before = src.lines(prefix);
    let call = src.lines(std::slice::from_ref(produce));
    let store = src.lines(std::slice::from_ref(write));
    let yes = src.lines(&g.then_block.stmts);
    let no = src.tail(b);
    let cond = src.text(g.cond.span);
    let inverted = format!("!({cond})");
    let yes_store = store.clone() + &yes;
    let no_store = store.clone() + &no;
    let sunk = branch(cond, &yes_store, &no_store);
    let reverse = branch(&inverted, &no_store, &yes_store);
    let bound_direct = format!(
        "let learn_test = {cond};\n{store}{}",
        branch("learn_test", &yes, &no)
    );
    let mut tails = vec![
        ("original", src.rest(b, prefix.len() + 1)),
        ("invert", store.clone() + &src.inverted(g, &no)),
        ("sink", sunk),
        ("invert-sink", reverse),
        ("bind-test", bound_direct.clone()),
    ];
    if let [s] = &g.then_block.stmts[..] {
        if let StmtKind::Return(Some(hit)) = &s.kind {
            let result = branch(cond, src.text(hit.span), src.text(miss.span));
            tails.push((
                "join-result",
                format!(
                    "let learn_result = {};\n{store}return learn_result;\n",
                    result.trim_end()
                ),
            ));
        }
    }
    // The first three schedules are already tried by the single-edit pass.
    for (name, tail) in &tails[3..] {
        add(name, format!("{before}{call}{tail}"));
    }

    let saved = snapshot_field(src, &g.cond);
    if let Some((snapshot, guard)) = &saved {
        let late = branch(guard, &yes_store, &no_store);
        let early = store.clone() + &branch(guard, &yes, &no);
        for (name, body) in [
            ("snapshot-field", format!("{call}{snapshot}{early}")),
            ("snapshot-before-call", format!("{snapshot}{call}{early}")),
            ("snapshot-sink", format!("{snapshot}{call}{late}")),
        ] {
            add(name, before.clone() + &body);
        }
    }

    // Keep the old proposal order intact when a two-arm join is available.
    // Also explore local rewrites on straight-line producers.
    let extend = |add: &mut dyn FnMut(&'static str, String)| {
        for (capture, guard) in
            std::iter::once(("", cond)).chain(saved.iter().map(|(s, g)| (s.as_str(), g.as_str())))
        {
            let test = format!("let learn_test = {guard};\n");
            let forward = branch("learn_test", &yes, &no);
            let backward = branch("!learn_test", &no, &yes);
            let inv = branch(&format!("!({guard})"), &no, &yes);
            let head = format!("{before}{capture}{call}");
            add("invert-bound", format!("{head}{test}{store}{backward}"));
            if !capture.is_empty() {
                add("snapshot-invert", format!("{head}{store}{inv}"));
                add("snapshot-bind", format!("{head}{test}{store}{forward}"));
                add(
                    "bind-late-snapshot",
                    format!("{before}{call}{capture}{test}{store}{forward}"),
                );
                add(
                    "snapshot-after-write",
                    format!("{before}{call}{store}{capture}{inv}"),
                );
            }
            // Start computing the next value earlier without changing the
            // state passed to the producer. Never split a compound update.
            // An unsuffixed literal needs the destination's expected type.
            // There is no computation to move for a constant store.
            if update.op == AssignOp::Assign
                && !matches!(
                    update.value.kind,
                    ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::OptionNone
                )
            {
                let next = format!("let learn_next = {};\n", src.text(update.value.span));
                let commit = format!("{} = learn_next;\n", src.text(update.place.span));
                let start = format!("{before}{capture}{next}{call}");
                add(
                    "stage-write",
                    format!("{start}{commit}{}", branch(guard, &yes, &no)),
                );
                add("stage-bind", format!("{start}{test}{commit}{forward}"));
                add("stage-invert", format!("{start}{test}{commit}{backward}"));
            }
        }
    };

    let Some((base, choice, read, join)) = join_point(src, prefix, output) else {
        return extend(add);
    };
    let head = src.lines(base);
    let hoist = format!(
        "{head}{read}{}{call}",
        src.lines(std::slice::from_ref(choice))
    );
    let partial = format!("{head}{read}let {} = {join};\n", output.name.name);
    let split = |pre: &str, a: &str, b: &str| {
        let a = format!("{read}{call}{a}");
        let b = format!("{read}{call}{b}");
        format!("{pre}{}\n", src.distribute(choice, [&a, &b]).unwrap())
    };
    for (i, (_, tail)) in tails.iter().enumerate() {
        add("join-after-call", partial.clone() + tail);
        if i != 0 {
            add("split-exits", split(&head, tail, tail));
            if !read.is_empty() {
                add("hoist-exits", hoist.clone() + tail);
            }
        }
    }
    // Permit a different order on the two paths (e.g. a cache hit vs fill).
    for (_, tail) in &tails[2..4] {
        add("split-first", split(&head, tail, &tails[0].1));
        add("split-second", split(&head, &tails[0].1, tail));
    }

    extend(add);
    let Some((snapshot, guard)) = saved else {
        return;
    };
    let StmtKind::Let(binding) = &choice.kind else {
        return;
    };
    let selected = src.lines(std::slice::from_ref(choice));
    let early = store.clone() + &branch(&guard, &yes, &no);
    let bound = format!("let learn_test = {guard};\n{store}");
    let bound_copy = bound.clone() + &branch("learn_test", &yes, &no);
    let orders = [
        early.clone(),
        store.clone() + &branch(&format!("!({guard})"), &no, &yes),
        bound_copy.clone(),
        bound + &branch("!learn_test", &no, &yes),
        branch(&guard, &yes_store, &no_store),
        branch(&format!("!({guard})"), &no_store, &yes_store),
    ];
    let shared = format!("{head}{snapshot}");
    let common = format!("{read}{snapshot}{call}");
    let normal = common.clone() + &early;
    for (i, tail) in orders.iter().enumerate() {
        // Vary the lifetime of the copy independently of the join point.
        add(
            "snapshot-before-match",
            format!("{shared}{selected}{read}{call}{tail}"),
        );
        add(
            "snapshot-join",
            format!(
                "{head}{read}{snapshot}let {} = {join};\n{tail}",
                output.name.name
            ),
        );
        add("snapshot-split", split(&shared, tail, tail));
        let local = common.clone() + tail;
        add(
            "split-snapshot",
            format!("{head}{}\n", src.distribute(choice, [&local; 2]).unwrap()),
        );
        if i > 0 {
            // Let either arm finish immediately. The remaining arm keeps its
            // original value and reaches a single common continuation.
            for arm in 0..2 {
                let mut exits = [None; 2];
                exits[arm] = Some(local.as_str());
                let peeled = src.rewrite_arms(choice, exits).unwrap();
                add(
                    if arm == 0 {
                        "peel-first"
                    } else {
                        "peel-second"
                    },
                    format!("{head}let {} = {peeled};\n{normal}", binding.name.name),
                );
            }
        }
    }

    // A local copy may pay off on only one path. Vary the storage and
    // write order independently, leaving all calls inside their own arm.
    let direct = [store.clone() + &branch(cond, &yes, &no), bound_direct];
    let copied = [&early, &bound_copy];
    for local in &copied {
        let captured = format!("{read}{snapshot}{call}{local}");
        for tail in &direct {
            let borrowed = format!("{read}{call}{tail}");
            for arms in [
                [&captured[..], &borrowed[..]],
                [&borrowed[..], &captured[..]],
            ] {
                let body = src.distribute(choice, arms).unwrap();
                add("mixed-borrow", format!("{head}{body}\n"));
            }
        }
    }

    // Move the simple read across the join independently of the copy.
    // Both reads must see exactly the values expected at the opaque calls.
    if !read.is_empty() {
        for tail in &copied {
            add(
                "hoist-before-copy",
                format!("{head}{read}{selected}{snapshot}{call}{tail}"),
            );
            add(
                "hoist-with-copy",
                format!("{head}{read}{snapshot}{selected}{call}{tail}"),
            );
        }
    }

    // Compose a local copy with inversions of the leading early exits.
    if (1..=8).contains(&base.len()) && base.iter().all(|s| exit(s).is_some()) {
        for tail in &copied {
            let mut tree = format!("{selected}{read}{snapshot}{call}{tail}");
            for (i, s) in base.iter().enumerate().rev() {
                tree = src.inverted(exit(s).unwrap(), &tree);
                add("nested-snapshot", src.lines(&base[..i]) + &tree);
            }
        }
    }
}
