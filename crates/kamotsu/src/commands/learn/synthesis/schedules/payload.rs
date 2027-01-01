//! Try reading return payloads before the producer. The producer and the
//! subsequent write can both invalidate a read, even with identical exits
//! and post-state. Admission must check the active payload on every path.
use super::{block, exit, Block, ExprKind, Source, StmtKind};
use makoto_syntax::ast::{BinaryOp, Expr};

// Only speculate field projections and total operations on them. Exclude
// projections of the producer's own result, which isn't in scope yet.
fn eligible(expr: &Expr, output: &str) -> bool {
    let field = |mut e: &Expr| {
        if !matches!(e.kind, ExprKind::Field { .. }) {
            return false;
        }
        while let ExprKind::Field { base, .. } = &e.kind {
            e = base;
        }
        matches!(&e.kind, ExprKind::Path(p) if p.name.name != output)
    };
    match &expr.kind {
        ExprKind::Binary {
            lhs,
            rhs,
            op:
                BinaryOp::BitAnd
                | BinaryOp::BitOr
                | BinaryOp::BitXor
                | BinaryOp::AddWrap
                | BinaryOp::SubWrap
                | BinaryOp::MulWrap,
            ..
        } => field(lhs) && field(rhs),
        _ => field(expr),
    }
}

pub(super) fn fields<'a>(g: &'a super::IfExpr, output: &str) -> Option<(&'a Expr, Vec<&'a Expr>)> {
    let [ret] = g.then_block.stmts.as_slice() else {
        return None;
    };
    let StmtKind::Return(Some(hit)) = &ret.kind else {
        return None;
    };
    let ExprKind::Call(result) = &hit.kind else {
        return None;
    };
    result.callee.prefix.as_ref()?;
    let fields: Vec<_> = result
        .args
        .iter()
        .filter(|arg| arg.borrow.is_none() && eligible(&arg.expr, output))
        .take(2)
        .map(|arg| &arg.expr)
        .collect();
    Some((hit, fields))
}

// Pair the reads with the rebuilt constructor so other schedules can
// move the same subset without rewriting unrelated uses of the fields.
pub(super) fn variants(src: &Source<'_>, g: &super::IfExpr, output: &str) -> Vec<(String, String)> {
    let Some((hit, fields)) = fields(g, output) else {
        return vec![];
    };
    let mut variants = Vec::new();
    // Each argument independently and the pair together, keeping the
    // original order of evaluation within the chosen subset.
    for mask in 1..(1 << fields.len()) {
        let mut reads = String::new();
        let mut value = String::new();
        let mut start = hit.span.lo;
        for (i, field) in fields.iter().enumerate() {
            if mask & (1 << i) == 0 {
                continue;
            }
            let span = field.span;
            let local = format!("learn_payload{i}");
            reads.push_str(&format!("let {local} = {};\n", src.text(span)));
            value.push_str(&src.0[start as usize..span.lo as usize]);
            value.push_str(&local);
            start = span.hi;
        }
        value.push_str(&src.0[start as usize..hit.span.hi as usize]);
        variants.push((reads, value));
    }
    variants
}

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
    let before = src.lines(prefix);
    let call = src.lines(std::slice::from_ref(produce));
    let store = src.lines(std::slice::from_ref(write));
    let cond = src.text(g.cond.span);
    let miss = block(&src.tail(b));
    for (reads, value) in variants(src, g, &output.name.name) {
        let yes = block(&format!("return {value};"));
        add(
            "hoist-payload",
            format!("{before}{reads}{call}{store}if {cond} {yes} else {miss}\n"),
        );
        add(
            "hoist-payload-bind",
            format!(
                "{before}{reads}{call}let learn_test = {cond};\n{store}if learn_test {yes} else {miss}\n"
            ),
        );
    }
}
