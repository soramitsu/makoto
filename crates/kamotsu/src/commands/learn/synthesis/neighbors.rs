//! Local, speculative rewrites of one body. Nothing here inspects a callee.
//! A syntactically legal schedule can change a call's arguments or a return
//! value. Only the independent all-input checker can admit a new search node.
use makoto_base::{FileId, Span};
use makoto_syntax::{
    ast::{Block, Else, Expr, ExprKind, ItemKind, MatchExpr, StmtKind},
    parse_file, FileRole,
};
use std::{collections::BTreeSet, ops::Range};

const HEADER: &str = "fn candidate() ";
const MAX_BYTES: usize = 65536;

type Edit = (Range<usize>, String);
type Rule = (&'static str, Edit);

fn range(span: Span) -> Range<usize> {
    span.lo as usize..span.hi as usize
}

pub(super) fn neighbors(body: &str, limit: usize) -> Vec<(&'static str, String)> {
    if limit == 0 || body.len() > MAX_BYTES {
        return vec![];
    }
    let source = format!("{HEADER}{body}");
    let (file, errors) = parse_file(FileId(0), FileRole::Impl, &source);
    if errors.has_errors() || file.items.len() != 1 {
        return vec![];
    }
    let ItemKind::Fn(f) = &file.items[0].kind else {
        return vec![];
    };
    let Some(root) = &f.body else {
        return vec![];
    };
    let Ok(original) = makoto_syntax::format(&source) else {
        return vec![];
    };
    let mut search = Search {
        src: &source,
        seen: BTreeSet::from([original]),
        out: vec![],
        limit,
    };
    search.visit(root, 0);
    search.out
}

struct Search<'a> {
    src: &'a str,
    seen: BTreeSet<String>,
    out: Vec<(&'static str, String)>,
    limit: usize,
}

impl Search<'_> {
    fn text(&self, span: Span) -> &str {
        &self.src[range(span)]
    }

    // Edits are disjoint and in source order. Format the wrapper so that
    // moves between nesting levels yield stable, deduplicated bodies.
    fn emit(&mut self, name: &'static str, edits: &[&Edit]) {
        if self.out.len() >= self.limit {
            return;
        }
        let mut candidate = self.src.to_string();
        for (span, value) in edits.iter().rev() {
            candidate.replace_range(span.clone(), value);
        }
        let Ok(formatted) = makoto_syntax::format(&candidate) else {
            return;
        };
        let Some((_, contents)) = formatted.split_once('{') else {
            return;
        };
        let body = format!("{{{}", contents.trim_end());
        if body.len() <= MAX_BYTES && self.seen.insert(formatted) {
            self.out.push((name, body));
        }
    }

    // Walk from the exits back to the entry. Include a final match both
    // with and without its optional semicolon.
    fn visit(&mut self, block: &Block, depth: usize) {
        if depth > 16 || self.out.len() >= self.limit {
            return;
        }
        if let Some(tail) = &block.tail {
            self.control(tail, Some(tail.span), depth);
        }
        for (i, stmt) in block.stmts.iter().enumerate().rev() {
            if self.out.len() >= self.limit {
                return;
            }
            if let StmtKind::Expr(e) = &stmt.kind {
                let terminal = block.tail.is_none() && i + 1 == block.stmts.len();
                self.control(&e.expr, terminal.then_some(stmt.span), depth);
            }
        }
        for (name, edit) in self.exits(block) {
            self.emit(name, &[&edit]);
        }
        for pair in block.stmts.windows(2).rev() {
            if self.out.len() >= self.limit {
                return;
            }
            let (a, b) = (&pair[0], &pair[1]);
            if matches!(
                (&a.kind, &b.kind),
                (StmtKind::Assign(_), StmtKind::Let(_))
                    | (StmtKind::Let(_), StmtKind::Assign(_))
                    | (StmtKind::Let(_), StmtKind::Let(_))
            ) {
                let swap = (
                    a.span.lo as usize..b.span.hi as usize,
                    format!("{}\n{}", self.text(b.span), self.text(a.span)),
                );
                self.emit("swap-adjacent", &[&swap]);
            }
        }
    }

    fn control(&mut self, expr: &Expr, terminal: Option<Span>, depth: usize) {
        match &expr.kind {
            ExprKind::Block(b) => self.visit(b, depth + 1),
            ExprKind::If(i) => {
                self.visit(&i.then_block, depth + 1);
                if let Some(Else::Block(b)) = &i.else_branch {
                    self.visit(b, depth + 1);
                }
            }
            ExprKind::Match(m) => {
                if let [a, b] = m.arms.as_slice() {
                    if let (ExprKind::Block(left), ExprKind::Block(right)) =
                        (&a.body.kind, &b.body.kind)
                    {
                        if let Some(span) = terminal {
                            self.join(m, span, left, right);
                        }
                        // A simultaneous rewrite can jump across a pair of
                        // unprofitable single-arm edits. Avoid a full product.
                        let first = self.exits(left);
                        let second = self.exits(right);
                        // First align unlike schedules in either direction.
                        // Test already bound in one arm? Bind in the other,
                        // then try the inverse (inline both).
                        for rule in ["advance-test", "defer-test"] {
                            if let Some((_, edit)) =
                                first.iter().chain(&second).find(|(k, _)| *k == rule)
                            {
                                self.emit(rule, &[edit]);
                            }
                        }
                        for (family, edit) in &first {
                            if let Some((_, other)) = second.iter().find(|(k, _)| k == family) {
                                self.emit("schedule-both-arms", &[edit, other]);
                            }
                        }
                        for (family, edit) in first.iter().chain(&second) {
                            self.emit(family, &[edit]);
                        }
                        for (a, lhs) in first.iter().take(2) {
                            for (b, rhs) in second.iter().take(2) {
                                if a != b {
                                    self.emit("schedule-mixed-arms", &[lhs, rhs]);
                                }
                            }
                        }
                    }
                }
                for arm in &m.arms {
                    if let ExprKind::Block(b) = &arm.body.kind {
                        self.visit(b, depth + 1);
                    }
                }
            }
            _ => {}
        }
    }

    // Pull the longest matching continuation out of the arms. Each
    // preamble still runs in the scope of its own pattern, and each arm
    // yields just its last distinct initializer to the shared binding.
    fn join(&mut self, m: &MatchExpr, span: Span, left: &Block, right: &Block) {
        if left.tail.as_ref().map(|e| self.text(e.span))
            != right.tail.as_ref().map(|e| self.text(e.span))
        {
            return;
        }
        let mut join = None;
        for (a, b) in left.stmts.iter().rev().zip(right.stmts.iter().rev()) {
            if let (StmtKind::Let(x), StmtKind::Let(y)) = (&a.kind, &b.kind) {
                if x.name.name == y.name.name
                    && x.mutable.is_none()
                    && y.mutable.is_none()
                    && x.ty.is_none()
                    && y.ty.is_none()
                {
                    join = Some((a, b, x, y));
                }
            }
            if self.text(a.span) != self.text(b.span) {
                break;
            }
        }
        let Some((a, b, x, y)) = join else { return };
        let suffix = &self.src[a.span.hi as usize..left.span.hi as usize - 1];
        if suffix.trim().is_empty() {
            return;
        }
        let mut arms = String::new();
        for ((block, stmt, var), arm) in [(left, a, x), (right, b, y)].into_iter().zip(&m.arms) {
            let prefix = &self.src[block.span.lo as usize..stmt.span.lo as usize];
            let pat = self.text(arm.pattern.span);
            let value = self.text(var.init.span);
            arms.push_str(&format!("{pat} => {prefix}{value}\n}},\n"));
        }
        let name = &x.name.name;
        let input = self.text(m.scrutinee.span);
        let code = format!("let {name} = match {input} {{\n{arms}}};\n{suffix}");
        self.emit("join-common-exit", &[&(range(span), code)]);
    }

    // Recognize both direct guards and previously bound tests. A deferred
    // test may observe the write. The proof must reject such stale reads.
    fn exits(&self, block: &Block) -> Vec<Rule> {
        let mut out = vec![];
        let (before, branch, no, end) = match (block.stmts.as_slice(), &block.tail) {
            ([before @ .., branch, miss], None) if matches!(miss.kind, StmtKind::Return(_)) => {
                let StmtKind::Expr(e) = &branch.kind else {
                    return out;
                };
                let ExprKind::If(g) = &e.expr.kind else {
                    return out;
                };
                if g.else_branch.is_some() {
                    return out;
                }
                (before, g, self.text(miss.span), miss.span.hi)
            }
            (stmts, tail) => {
                let (before, expr, end) = match (stmts, tail) {
                    (prefix, Some(e)) => (prefix, e.as_ref(), e.span.hi),
                    ([prefix @ .., last], None) => {
                        let StmtKind::Expr(e) = &last.kind else {
                            return out;
                        };
                        (prefix, &e.expr, last.span.hi)
                    }
                    _ => return out,
                };
                let ExprKind::If(g) = &expr.kind else {
                    return out;
                };
                let Some(Else::Block(other)) = &g.else_branch else {
                    return out;
                };
                let [miss] = other.stmts.as_slice() else {
                    return out;
                };
                if other.tail.is_some() || !matches!(miss.kind, StmtKind::Return(_)) {
                    return out;
                }
                (before, g, self.text(miss.span), end)
            }
        };
        if branch.let_pattern.is_some()
            || branch.then_block.tail.is_some()
            || !matches!(
                branch.then_block.stmts.last().map(|s| &s.kind),
                Some(StmtKind::Return(_))
            )
        {
            return out;
        }
        let guard = self.text(branch.cond.span);
        let yes = self.text(branch.then_block.span);
        let end = end as usize;
        let mut add = |name, start, code| out.push((name, (start..end, code)));
        if let Some((write, prefix)) = before
            .split_last()
            .filter(|(s, _)| matches!(s.kind, StmtKind::Assign(_)))
        {
            let store = self.text(write.span);
            let mut start = write.span.lo as usize;
            let mut test = guard;
            if let Some(s) = prefix.last() {
                if let StmtKind::Let(binding) = &s.kind {
                    if binding.mutable.is_none()
                        && binding.ty.is_none()
                        && guard == binding.name.name
                    {
                        start = s.span.lo as usize;
                        test = self.text(binding.init.span);
                        add(
                            "defer-test",
                            start,
                            format!("{store}\nif {test} {yes}\n{no}"),
                        );
                    }
                }
            }
            if start == write.span.lo as usize {
                if let Some(name) = ["learn_test", "learn_condition"]
                    .into_iter()
                    .find(|&n| !self.text(block.span).contains(n))
                {
                    add(
                        "advance-test",
                        start,
                        format!("let {name} = {guard};\n{store}\nif {name} {yes}\n{no}"),
                    );
                }
            }
            add(
                "sink-store",
                start,
                format!(
                    "if {test} {{\n{store}\n{}\n}}\n{store}\n{no}",
                    &yes[1..yes.len() - 1]
                ),
            );
        }
        add(
            "invert-terminal-test",
            branch.span.lo as usize,
            format!("if !({guard}) {{\n{no}\n}}\n{}", &yes[1..yes.len() - 1]),
        );
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commands::learn::proof;
    use makoto_core::FnId;
    use makoto_front::{check_linked_package_as, LanguageProfile, Options};

    // Exercise both the parser and the all-input admission boundary. In
    // particular a constant predicate implementation gives no permission
    // to change the input supplied to the opaque predicate.
    fn admitted(input: &str, candidate: &str) -> bool {
        let src = format!(
            r#"
            #[derive(Copy)]
            struct State {{ n: u8, key: Option<u8>, limit: u8 }}
            fn test(v: u8, bound: u8) -> bool {{ true }}
            fn exact(s: &mut State) -> u8 {input}
            fn preview(s: &mut State) -> u8 {candidate}
            fn main() {{}}
            "#
        );
        let p = check_linked_package_as(
            LanguageProfile::V0_2,
            &[("src/main.mkt", src.as_bytes())],
            &Options::default(),
            &[],
        )
        .unwrap()
        .program;
        let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
        proof::semantic_state(&p, id("exact"), id("preview")).is_ok()
    }

    const SPLIT: &str = r#"{
        match s.key {
            Some(x) => {
                let v = x;
                let ok = test(v, s.limit);
                s.n = 2;
                if ok { return v; }
                return 0;
            },
            None => {
                s.key = Some(1u8);
                let v = 1u8;
                let ok = test(v, s.limit);
                s.n = 2;
                if ok { return v; }
                return 0;
            },
        }
    }"#;

    #[test]
    fn rejoin_preserves_preamble_and_shared_exit() {
        let variants = neighbors(SPLIT, 32);
        let (kind, body) = &variants[0];
        assert_eq!(*kind, "join-common-exit");
        assert!(body.contains("let v = match s.key"));
        assert_eq!(body.matches("test(").count(), 1);
        assert_eq!(body.matches("s.key =").count(), 1);
        assert!(admitted(SPLIT, body));
        assert!(variants
            .iter()
            .any(|(name, _)| *name == "schedule-mixed-arms"));
        assert!(variants
            .iter()
            .any(|(name, _)| *name == "schedule-both-arms"));
        assert_eq!(neighbors(SPLIT, 2), variants[..2]);
        assert_eq!(
            variants
                .iter()
                .map(|(_, s)| s)
                .collect::<BTreeSet<_>>()
                .len(),
            variants.len()
        );
        assert!(neighbors(SPLIT, 0).is_empty());
        assert!(neighbors("{ let x = ; }", 8).is_empty());
        assert!(neighbors("{} fn extra() {}", 8).is_empty());
    }

    #[test]
    fn opposite_orders_are_neighbors_but_stale_opaque_inputs_are_rejected() {
        let mixed = SPLIT
            .replacen(
                "let ok = test(v, s.limit);\n                s.n = 2;\n                if ok",
                "s.n = 2; if test(v, s.limit)",
                1,
            )
            .replace(
                "if ok { return v; }\n                return 0;",
                "if ok { return v; } else { return 0; }",
            );
        for stale in [false, true] {
            let input = if stale {
                mixed.replace("s.limit", "s.n")
            } else {
                mixed.clone()
            };
            let variants = neighbors(&input, 2);
            assert_eq!(variants[0].0, "advance-test");
            assert_eq!(variants[1].0, "defer-test");
            for (_, candidate) in variants {
                assert_eq!(admitted(&input, &candidate), !stale);
            }
        }
    }
}
