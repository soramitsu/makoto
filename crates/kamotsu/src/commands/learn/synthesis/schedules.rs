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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commands::learn::proof;
    use makoto_core::{FnId, Program};
    use makoto_front::{check_linked_package_as, LanguageProfile, Options};
    use makoto_syntax::{ast::ItemKind, parse_file, FileRole};

    #[test]
    fn read_and_write_motion_must_preserve_opaque_inputs_and_final_state() {
        let src = r#"
            #[derive(Copy)]
            struct State { x: u8, saved: Option<u8> }
            fn read(s: &State) -> bool { s.x == 0 }
            fn exact(s: &mut State) -> u8 {
                let y = match s.saved {
                    Some(v) => v,
                    None => { s.x = 7; 1u8 }
                };
                let old_x = s.x;
                s.x = y;
                if read(&s) { return old_x; }
                0
            }
            fn preview(x: &mut State) -> u8 { 99 }
            fn main() {}
        "#;
        let checks = check_schedules(src);
        assert_eq!(
            checks,
            [
                ("distribute-match", true),
                ("hoist-read", false),
                ("invert-exit", true),
                ("sink-write", false),
            ]
        );
    }

    #[test]
    fn staging_a_write_cannot_reuse_a_pre_call_value() {
        let src = r#"
            #[derive(Copy)]
            struct State { x: u8 }
            fn produce(s: &mut State) -> bool { s.x = 7; true }
            fn exact(s: &mut State) -> u8 {
                let ok = produce(&mut s);
                s.x = s.x +% 1;
                if ok { return 1u8; }
                0u8
            }
            fn preview(t: &mut State) -> u8 { 99 }
            fn main() {}
        "#;
        let checks = check_schedules(src);
        assert!(checks.contains(&("bind-test", true)));
        for family in ["stage-write", "stage-bind", "stage-invert"] {
            assert!(checks.contains(&(family, false)), "{family}: {checks:?}");
        }
        for update in ["s.x ^= 1", "s.x = 7"] {
            let checks = check_schedules(&src.replace("s.x = s.x +% 1", update));
            assert!(!checks.iter().any(|(name, _)| name.starts_with("stage-")));
        }
    }

    #[test]
    fn composed_schedules_rejoin_and_preserve_borrowed_fields() {
        let src = r#"
            #[derive(Copy)]
            struct State { x: u8, limit: u8, saved: Option<u8> }
            fn produce(s: &State, v: u8, n: u8) -> u8 { n ^ v }
            fn test(v: u8, limit: &u8) -> bool { v == limit }
            fn exact(s: &mut State) -> u8 {
                let y = match s.saved {
                    Some(v) => v,
                    None => { s.saved = Some(2u8); 2u8 }
                };
                let n = s.x;
                let out = produce(&s, y, n);
                s.x = n +% 1;
                if test(out, &s.limit) { return out; }
                n
            }
            fn preview(t: &mut State) -> u8 { 99 }
            fn main() {}
        "#;
        let checks = check_schedules(src);
        assert!(checks.len() > 16 && checks.len() <= super::super::MAX_ATTEMPTS);
        for family in [
            "join-after-call",
            "split-first",
            "split-second",
            "snapshot-before-call",
            "bind-test",
            "join-result",
            "hoist-exits",
            "split-exits",
            "stage-write",
            "stage-bind",
            "snapshot-bind",
            "snapshot-after-write",
            "mixed-borrow",
            "hoist-before-copy",
            "hoist-with-copy",
            "snapshot-join",
            "split-snapshot",
            "snapshot-split",
            "snapshot-before-match",
            "peel-first",
            "peel-second",
            "partial-join",
            "partial-input",
            "bind-split",
            "lift-split",
            "reverse-split",
            "reverse-join",
            "stage-join",
            "stage-split",
        ] {
            assert!(checks.contains(&(family, true)), "{family}: {checks:?}");
        }
        assert!(checks.iter().all(|(_, ok)| *ok), "{checks:?}");
        // A lifted read cannot cross an arm that writes the observed
        // field. Splitting the input preserves the read in its own arm.
        let stale = check_schedules(&src.replace("s.saved = Some", "s.x = 7; s.saved = Some"));
        for family in [
            "partial-join",
            "lift-split",
            "reverse-join",
            "stage-join",
            "stage-split",
        ] {
            assert!(stale.contains(&(family, false)), "{family}");
        }
        for family in ["partial-input", "bind-split"] {
            assert!(stale.contains(&(family, true)), "{family}");
            assert!(!stale.contains(&(family, false)), "{family}");
        }
        assert!(stale.contains(&("reverse-split", false)));
        assert!(stale.contains(&("reverse-split", true)));
        let fallback = check_schedules(&src.replace("None =>", "_ =>"));
        assert!(!fallback.iter().any(|(f, _)| f.starts_with("reverse-")));
        // Either arm may copy, with two independent write orders per arm.
        assert_eq!(
            checks.iter().filter(|(f, _)| *f == "mixed-borrow").count(),
            8
        );
        // The initial match may itself change the field, independently of
        // the producer. Only a read moved above it should become stale.
        let changed =
            check_schedules(&src.replace("s.saved = Some", "s.limit = 0; s.saved = Some"));
        assert!(changed.contains(&("hoist-with-copy", false)));
        assert!(changed.contains(&("hoist-before-copy", true)));
        assert!(changed.contains(&("mixed-borrow", true)));
        // Now the borrowed field must include the update, even though the
        // explicit return and final assignment are identical in the source.
        let dependent = check_schedules(&src.replace("&s.limit", "&s.x"));
        for family in [
            "snapshot-field",
            "snapshot-before-call",
            "snapshot-sink",
            "stage-bind",
            "snapshot-bind",
            "mixed-borrow",
            "hoist-before-copy",
            "hoist-with-copy",
            "snapshot-join",
            "split-snapshot",
            "snapshot-split",
            "snapshot-before-match",
            "peel-first",
            "peel-second",
            "partial-join",
            "partial-input",
            "bind-split",
            "lift-split",
            "reverse-split",
            "reverse-join",
            "stage-join",
            "stage-split",
            "invert-sink",
            "join-result",
            "bind-test",
        ] {
            assert!(
                dependent.contains(&(family, false)),
                "{family}: {dependent:?}"
            );
        }
        let guarded = src.replace("let y = match", "if s.x == 7 { return s.x; } let y = match");
        let independent = check_schedules(&guarded);
        let dependent_guard = check_schedules(&guarded.replace("&s.limit", "&s.x"));
        for family in ["nested-snapshot", "guard-join", "guard-split"] {
            assert!(independent.contains(&(family, true)));
            assert!(dependent_guard.contains(&(family, false)));
        }
        assert!(dependent.contains(&("stage-write", true)));
        assert!(dependent.contains(&("stage-write", false)));
        assert!(dependent.contains(&("snapshot-after-write", true)));
        assert!(dependent.contains(&("join-after-call", true)));
        assert!(dependent.contains(&("join-after-call", false)));
    }

    pub(super) fn check_schedules(src: &str) -> Vec<(&'static str, bool)> {
        let ast = parse_file(FileId(0), FileRole::Impl, src).0;
        let find = |name: &str| {
            ast.items
                .iter()
                .find_map(|item| match &item.kind {
                    ItemKind::Fn(f) if f.name.name == name => Some(f),
                    _ => None,
                })
                .unwrap()
        };
        let id = |p: &Program, name: &str| {
            FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32)
        };
        let mut checks = vec![];
        for (name, body) in propose(src, find("exact"), find("preview")) {
            let text = src.replace("{ 99 }", &body);
            let p = check_linked_package_as(
                LanguageProfile::V0_2,
                &[("src/main.mkt", text.as_bytes())],
                &Options::default(),
                &[],
            )
            .unwrap()
            .program;
            let proof = proof::semantic_state(&p, id(&p, "exact"), id(&p, "preview"));
            checks.push((name, proof.is_ok()));
        }
        checks
    }
}
