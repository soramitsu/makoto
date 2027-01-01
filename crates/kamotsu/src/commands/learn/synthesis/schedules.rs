//! Search over control-flow trees assembled from one entry's operations.
//! Calls are atomic. Do not look up a callee or use its body or return value
//! to simplify a guard. Moving a read or write is speculative until proved.
mod continuations;
mod exits;
mod forks;
mod guards;
mod paths;
mod payload;

use makoto_base::{FileId, Span};
use makoto_syntax::{
    ast::{Block, ExprKind, FnItem, IfExpr, Stmt, StmtKind},
    lexer::{lex, Punct, TokenKind},
};

fn exit(stmt: &Stmt) -> Option<&IfExpr> {
    let StmtKind::Expr(e) = &stmt.kind else {
        return None;
    };
    let ExprKind::If(i) = &e.expr.kind else {
        return None;
    };
    (i.let_pattern.is_none()
        && i.else_branch.is_none()
        && matches!(i.then_block.stmts.last()?.kind, StmtKind::Return(_)))
    .then_some(i)
}

fn indent(s: &str) -> String {
    s.lines().map(|l| format!("    {l}\n")).collect()
}

fn block(s: &str) -> String {
    format!("{{\n{}}}", indent(s))
}

pub(in crate::commands::learn) fn rename(
    mut body: String,
    teacher: &FnItem,
    student: &FnItem,
) -> String {
    // Simultaneous substitution on tokens, leaving projections, strings
    // and comments alone. Capture or shadowing still needs the Core proof.
    if teacher
        .params
        .iter()
        .zip(&student.params)
        .all(|(a, b)| a.name.name == b.name.name)
    {
        return body;
    }
    let tokens = lex(FileId(0), &body).tokens;
    for (i, token) in tokens.iter().enumerate().rev() {
        let TokenKind::Ident(name) = &token.kind else {
            continue;
        };
        if i > 0
            && matches!(
                tokens[i - 1].kind,
                TokenKind::Punct(Punct::Dot | Punct::ColonColon)
            )
        {
            continue;
        }
        if let Some((_, new)) = teacher
            .params
            .iter()
            .zip(&student.params)
            .find(|(a, _)| a.name.name == *name)
        {
            body.replace_range(
                token.span.lo as usize..token.span.hi as usize,
                &new.name.name,
            );
        }
    }
    body
}

struct Source<'a>(&'a str);
impl Source<'_> {
    fn text(&self, s: Span) -> &str {
        &self.0[s.lo as usize..s.hi as usize]
    }

    fn lines(&self, stmts: &[Stmt]) -> String {
        stmts
            .iter()
            .map(|s| {
                // Strip the original nesting from multiline expressions before
                // splicing them into their new parent.
                let text = self.text(s.span);
                let mut lines = text.lines();
                let first = lines.next().unwrap_or_default();
                let pad = lines
                    .clone()
                    .filter(|l| !l.trim().is_empty())
                    .map(|l| l.len() - l.trim_start().len())
                    .min()
                    .unwrap_or(0);
                let mut out = format!("{first}\n");
                for line in lines {
                    out.push_str(line.get(pad..).unwrap_or(line));
                    out.push('\n');
                }
                out
            })
            .collect()
    }

    fn tail(&self, b: &Block) -> String {
        b.tail
            .as_ref()
            .map(|e| format!("return {};\n", self.text(e.span)))
            .unwrap_or_default()
    }

    fn rest(&self, b: &Block, i: usize) -> String {
        self.lines(&b.stmts[i..]) + &self.tail(b)
    }

    // Give the continuation its own scope in each arm. This removes the
    // join and lets each branch use a different binding for the result.
    fn distribute(&self, stmt: &Stmt, rest: [&str; 2]) -> Option<String> {
        self.rewrite_arms(stmt, rest.map(Some))
    }

    // An untouched arm still yields its original value to the binding.
    // The other arm may return early with its own continuation.
    fn rewrite_arms(&self, stmt: &Stmt, rest: [Option<&str>; 2]) -> Option<String> {
        self.ordered_arms(stmt, rest, false)
    }

    // Keep each suffix attached to its pattern when exchanging arm order.
    fn ordered_arms(&self, stmt: &Stmt, rest: [Option<&str>; 2], reverse: bool) -> Option<String> {
        self.guarded_arms(stmt, rest, reverse, "")
    }

    // A displaced guard must still run before any effects in either arm.
    fn guarded_arms(
        &self,
        stmt: &Stmt,
        rest: [Option<&str>; 2],
        reverse: bool,
        guards: &str,
    ) -> Option<String> {
        self.scheduled_arms(stmt, rest, reverse, [guards; 2], None)
    }

    // The optional read is inserted at a statement boundary in one
    // arm's existing block. Preserve every side effect in that block.
    fn scheduled_arms(
        &self,
        stmt: &Stmt,
        rest: [Option<&str>; 2],
        reverse: bool,
        headers: [&str; 2],
        insert: Option<(usize, usize, &str)>,
    ) -> Option<String> {
        let StmtKind::Let(binding) = &stmt.kind else {
            return None;
        };
        let ExprKind::Match(m) = &binding.init.kind else {
            return None;
        };
        if m.arms.len() != 2 || binding.mutable.is_some() || binding.ty.is_some() {
            return None;
        }
        let mut arms = String::new();
        for i in if reverse { [1, 0] } else { [0, 1] } {
            let arm = &m.arms[i];
            let rest = rest[i];
            let guards = headers[i];
            let pattern = self.text(arm.pattern.span);
            let Some(rest) = rest else {
                let value = self.text(arm.body.span);
                if guards.is_empty() {
                    arms.push_str(&format!("{pattern} => {value},\n"));
                } else {
                    let guarded = block(&format!("{guards}{value}"));
                    arms.push_str(&format!("{pattern} => {guarded},\n"));
                }
                continue;
            };
            let (pre, value) = match &arm.body.kind {
                ExprKind::Block(bb) => {
                    let pre = match insert {
                        Some((arm, at, read)) if arm == i => {
                            let (left, right) = bb.stmts.split_at_checked(at)?;
                            self.lines(left) + read + &self.lines(right)
                        }
                        _ => self.lines(&bb.stmts),
                    };
                    (pre, self.text(bb.tail.as_ref()?.span))
                }
                _ if insert.is_some_and(|(arm, _, _)| arm == i) => return None,
                _ => (String::new(), self.text(arm.body.span)),
            };
            let code = format!("{guards}{pre}let {} = {value};\n{rest}", binding.name.name);
            arms.push_str(&format!("{pattern} => {},\n", block(&code)));
        }
        Some(format!(
            "match {} {}",
            self.text(m.scrutinee.span),
            block(&arms)
        ))
    }

    fn split(&self, b: &Block, i: usize) -> Option<String> {
        if !matches!(&b.stmts[i].kind, StmtKind::Let(l) if matches!(l.init.kind, ExprKind::Match(_)))
        {
            return None;
        }
        let rest = self.rest(b, i + 1);
        if rest.is_empty() {
            return None;
        }
        Some(self.distribute(&b.stmts[i], [&rest; 2])? + "\n")
    }

    fn inverted(&self, g: &IfExpr, rest: &str) -> String {
        let cond = self.text(g.cond.span);
        let hit = block(&self.lines(&g.then_block.stmts));
        let miss = block(rest);
        format!("if !({cond}) {miss} else {hit}\n")
    }
}

pub(super) fn propose(
    source: &str,
    teacher: &FnItem,
    student: &FnItem,
) -> Vec<(&'static str, String)> {
    let Some(b) = &teacher.body else {
        return vec![];
    };
    if b.stmts.len() > 128 || b.span.hi - b.span.lo > 65536 {
        return vec![];
    }
    let src = Source(source);
    let mut proposals = vec![];
    let mut add = |name, code: String| {
        if proposals.len() >= super::MAX_ATTEMPTS {
            return;
        }
        let body = rename(block(&code), teacher, student);
        if !proposals.iter().any(|(_, s)| s == &body) {
            proposals.push((name, body));
        }
    };
    // Reconstruct the decision list from the leaves back to the entry.
    // Try both hot-path orders and a shared continuation for cold exits.
    let n = b.stmts.iter().take_while(|s| exit(s).is_some()).count();
    if n > 0 && n <= 8 {
        let suffix = src.rest(b, n);
        if !suffix.is_empty() {
            let mut tree = suffix.clone();
            for s in b.stmts[..n].iter().rev() {
                tree = src.inverted(exit(s).unwrap(), &tree);
            }
            add("nested-continuation", tree);
            if n >= 2 {
                let guards = b.stmts[..n]
                    .iter()
                    .map(|s| format!("!({})", src.text(exit(s).unwrap().cond.span)))
                    .collect::<Vec<_>>()
                    .join(" && ");
                let last = exit(&b.stmts[n - 1]).unwrap();
                let cold = src.lines(&b.stmts[..n - 1]) + &src.lines(&last.then_block.stmts);
                add(
                    "combined-guards",
                    format!("if {guards} {} else {}", block(&suffix), block(&cold)),
                );
            }
        }
    }
    for (i, s) in b.stmts.iter().enumerate().take(32) {
        if let Some(split) = src.split(b, i) {
            add("distribute-match", src.lines(&b.stmts[..i]) + &split);
            if i == n && (1..=8).contains(&n) {
                let mut tree = split;
                for s in b.stmts[..n].iter().rev() {
                    tree = src.inverted(exit(s).unwrap(), &tree);
                }
                add("nested-match", tree);
            }
            if let Some(next) = b.stmts.get(i + 1) {
                if matches!(&next.kind, StmtKind::Let(l)
                    if matches!(l.init.kind, ExprKind::Field { .. } | ExprKind::Path(_)))
                {
                    let pre = src.lines(&b.stmts[..i]) + &src.lines(std::slice::from_ref(next));
                    add(
                        "hoist-read",
                        pre + &src.lines(std::slice::from_ref(s)) + &src.rest(b, i + 2),
                    );
                }
            }
        }
        if let Some(g) = exit(s) {
            let rest = src.rest(b, i + 1);
            if rest.is_empty() {
                continue;
            }
            let prefix = src.lines(&b.stmts[..i]);
            add("invert-exit", prefix + &src.inverted(g, &rest));
            if i + 1 == b.stmts.len() && i > 0 && matches!(b.stmts[i - 1].kind, StmtKind::Assign(_))
            {
                // A branch reading a destination may prevent sinking. This
                // is exactly what the independent symbolic replay checks.
                let write = src.lines(&b.stmts[i - 1..i]);
                let yes = write.clone() + &src.lines(&g.then_block.stmts);
                let no = write + &rest;
                add(
                    "sink-write",
                    format!(
                        "{}if {} {} else {}",
                        src.lines(&b.stmts[..i - 1]),
                        src.text(g.cond.span),
                        block(&yes),
                        block(&no)
                    ),
                );
            }
        }
    }
    // Keep the single edits first, then compose the continuation schedules.
    continuations::propose(&src, b, &mut add);
    payload::propose(&src, b, &mut add);
    forks::propose(&src, b, &mut add);
    paths::propose(&src, b, &mut add);
    guards::propose(&src, b, &mut add);
    exits::propose(&src, b, &mut add);
    paths::crossover::propose(&src, b, &mut add);
    paths::staged::propose(&src, b, paths::staged::Pass::Staged, &mut add);
    paths::guarded::propose(&src, b, &mut add);
    paths::staged::propose(&src, b, paths::staged::Pass::Mixed, &mut add);
    paths::separate::propose(&src, b, &mut add);
    paths::paired::propose(&src, b, &mut add);
    paths::whole::propose(&src, b, &mut add);
    paths::bridge::propose(&src, b, &mut add);
    paths::splice::propose(&src, b, paths::splice::Pass::Local, &mut add);
    paths::shared::propose(&src, b, &mut add);
    paths::splice::propose(&src, b, paths::splice::Pass::Boundary, &mut add);
    paths::weave::propose(&src, b, paths::weave::Pass::Snapshots, &mut add);
    paths::inverted::propose(&src, b, paths::inverted::Pass::Original, &mut add);
    paths::weave::propose(&src, b, paths::weave::Pass::Relay, &mut add);
    paths::hinge::propose(&src, b, paths::hinge::Pass::Independent, &mut add);
    paths::hinge::propose(&src, b, paths::hinge::Pass::Crossed, &mut add);
    paths::stride::propose(&src, b, paths::stride::Pass::Separate, &mut add);
    paths::inverted::propose(&src, b, paths::inverted::Pass::Recombine, &mut add);
    paths::stride::propose(&src, b, paths::stride::Pass::Placement, &mut add);
    paths::inverted::propose(&src, b, paths::inverted::Pass::Window, &mut add);
    paths::pivot::propose(&src, b, paths::pivot::Pass::Cached, &mut add);
    paths::pivot::propose(&src, b, paths::pivot::Pass::Fill, &mut add);
    paths::offset::propose(&src, b, paths::offset::Pass::Interleave, &mut add);
    paths::offset::propose(&src, b, paths::offset::Pass::Defer, &mut add);
    proposals
}
