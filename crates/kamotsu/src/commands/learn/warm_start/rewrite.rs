//! Recognize the search from its returned binding and exit condition. The
//! proposals keep the guard, updates and proof annotations in the source.
//! The normal checker must admit each proposal, including its initial state.
use makoto_base::FileId;
use makoto_syntax::ast::{
    BinaryOp, BorrowKind, CastKind, ClauseKind, Expr, ExprKind, File, FileRole, ItemKind, Param,
    Path, StmtKind, TypeKind,
};
use makoto_syntax::lexer::{lex, Kw, Punct, TokenKind};
use std::ops::Range;

#[derive(Clone, Copy)]
pub(super) enum Strategy {
    Direct,
    Bounded,
    Guarded,
    ColdFirst,
}

impl Strategy {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Direct => "direct",
            Self::Bounded => "bounded",
            Self::Guarded => "guarded",
            Self::ColdFirst => "cold-first",
        }
    }
}

pub(super) struct Loop {
    pub(super) params: Vec<Param>,
    pub(super) candidate: String,
    pub(super) target: String,
    pub(super) guard: String,
    signature: String,
    source: String,
    after_decl: usize,
    initializer: Range<usize>,
    projection: String,
}

fn unparen(mut expr: &Expr) -> &Expr {
    while let ExprKind::Paren(inner) = &expr.kind {
        expr = inner;
    }
    expr
}

fn variable(expr: &Expr) -> Option<&str> {
    match &unparen(expr).kind {
        ExprKind::Path(path) if path.prefix.is_none() => Some(&path.name.name),
        _ => None,
    }
}

// Path equality includes source spans. Compare the names of the built-in
// ordered types when matching a candidate to a bound in its invariant.
fn ordered_integer(kind: &TypeKind) -> Option<&str> {
    match kind {
        TypeKind::Int(ty) => Some(ty.as_str()),
        TypeKind::Path(path)
            if path.prefix.is_none() && matches!(path.name.name.as_str(), "BigInt" | "BigUint") =>
        {
            Some(&path.name.name)
        }
        _ => None,
    }
}

fn uint_path(path: &Path) -> bool {
    path.prefix
        .as_ref()
        .is_none_or(|module| matches!(module.name.as_str(), "uint" | "std::uint"))
}

// The checked Core signature establishes the identity of the U256 type.
fn is_u256(kind: &TypeKind) -> bool {
    matches!(kind, TypeKind::Path(path) if path.name.name == "U256" && uint_path(path))
}

fn uint_lt(path: &Path, file: &File) -> bool {
    path.name.name == "lt"
        && uint_path(path)
        && (path.prefix.is_some()
            || file.items.iter().any(|item| {
                matches!(&item.kind, ItemKind::Use(u)
                    if matches!(u.module.name.as_str(), "uint" | "std::uint")
                    && u.names().iter().any(|name| name.name == "lt"))
            }))
}

fn parameter(expr: &Expr, params: &[Param]) -> Option<String> {
    // A checked cast preserves the parameter value. A wrapping cast could
    // change the stopping threshold.
    let mut expr = unparen(expr);
    while let ExprKind::Cast {
        expr: inner,
        kind: CastKind::As,
        ..
    } = &expr.kind
    {
        expr = unparen(inner);
    }
    let name = variable(expr)?;
    params
        .iter()
        .any(|p| p.name.name == name)
        .then(|| name.to_owned())
}

// Only copy guards that read scalar values. In particular, do not accept a
// block with a shadowing binding or a call that can modify the candidate.
fn reads_candidate(expr: &Expr, candidate: &str) -> Option<bool> {
    let reads = |expr: &Expr| reads_candidate(expr, candidate);
    Some(match &unparen(expr).kind {
        ExprKind::Path(path) => path.prefix.is_none() && path.name.name == candidate,
        ExprKind::Int(_) | ExprKind::IntBound { .. } | ExprKind::Bool(_) => false,
        ExprKind::Field { base, .. } => reads(base)?,
        ExprKind::Cast { expr, .. } | ExprKind::Unary { operand: expr, .. } => reads(expr)?,
        ExprKind::Binary { lhs, rhs, .. } => reads(lhs)? | reads(rhs)?,
        ExprKind::Call(call) => {
            let mut found = false;
            for arg in &call.args {
                if arg.borrow == Some(BorrowKind::Mut) {
                    return None;
                }
                found |= reads(&arg.expr)?;
            }
            found
        }
        _ => return None,
    })
}

impl Loop {
    pub(super) fn parse(source: &str, teacher: &str) -> Result<Self, String> {
        let (file, diagnostics) = makoto_syntax::parse_file(FileId(0), FileRole::Impl, source);
        if diagnostics.has_errors() {
            return Err(format!("cannot parse implementation of {teacher}"));
        }
        let f = file
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Fn(f)
                    if f.name.name == teacher && item.vis.is_pub() && f.generics.is_none() =>
                {
                    Some(f)
                }
                _ => None,
            })
            .ok_or("warm start requires a public non-generic function")?;
        let result = f
            .ret
            .as_ref()
            .ok_or("warm start requires an integer result")?;
        // By-value parameters are immutable in Makoto. Excluding references
        // keeps the threshold fixed even if the search mutates other locals.
        let integer = |ty: &TypeKind| ordered_integer(ty).is_some() || is_u256(ty);
        if !integer(&result.kind)
            || f.params
                .iter()
                .any(|param| param.ghost.is_some() || !integer(&param.ty.kind))
        {
            return Err(
                "warm start requires by-value integer parameters and an integer result".into(),
            );
        }

        let body = f.body.as_ref().ok_or("missing search body")?;
        let shape =
            "warm start expects a mutable candidate, a while loop and the returned candidate";
        let (statements, returned) = match (&body.tail, body.stmts.as_slice()) {
            (Some(expr), stmts) => (stmts, expr.as_ref()),
            (None, [stmts @ .., last]) => match &last.kind {
                StmtKind::Return(Some(expr)) => (stmts, expr),
                _ => return Err(shape.into()),
            },
            _ => return Err(shape.into()),
        };
        let [prefix @ .., decl, search] = statements else {
            return Err(shape.into());
        };
        let (StmtKind::Let(seed), StmtKind::While(loop_)) = (&decl.kind, &search.kind) else {
            return Err(shape.into());
        };
        let candidate = &seed.name.name;
        if seed.mutable.is_none()
            || variable(returned) != Some(candidate)
            || loop_.let_pattern.is_some()
        {
            return Err(shape.into());
        }
        let is_param = |name: &str| f.params.iter().any(|p| p.name.name == name);
        if is_param(candidate)
            || !prefix.iter().all(|stmt| {
                matches!(&stmt.kind, StmtKind::Let(b) if b.mutable.is_none()
                && !is_param(&b.name.name) && b.name.name != *candidate)
            })
        {
            return Err(
                "warm start permits only unshadowed immutable setup before the candidate".into(),
            );
        }
        // Scan tokens through the loop end, including any deeply nested
        // expressions. A return, break or ? could bypass the exit test.
        let search_text = &source[body.span.lo as usize..search.span.hi as usize];
        if lex(FileId(0), search_text).tokens.iter().any(|token| {
            matches!(
                token.kind,
                TokenKind::Kw(Kw::Return | Kw::Break) | TokenKind::Punct(Punct::Question)
            )
        }) {
            return Err("warm start requires the while guard to be the only search exit".into());
        }

        let cond = &loop_.cond;
        let guard_error = "warm start expects a while guard comparing the candidate's score and a target parameter with >, < or uint::lt";
        let (lhs, rhs) = match &unparen(cond).kind {
            ExprKind::Binary {
                op: BinaryOp::Gt | BinaryOp::Lt,
                lhs,
                rhs,
                ..
            } => (lhs.as_ref(), rhs.as_ref()),
            ExprKind::Call(call) if call.generics.is_none() && uint_lt(&call.callee, &file) => {
                let [a, b] = call.args.as_slice() else {
                    return Err(guard_error.into());
                };
                if a.borrow.is_some() || b.borrow.is_some() {
                    return Err(guard_error.into());
                }
                (&a.expr, &b.expr)
            }
            _ => return Err(guard_error.into()),
        };
        let target = [(lhs, rhs), (rhs, lhs)]
            .into_iter()
            .find_map(|(score, limit)| {
                let name = parameter(limit, &f.params)?;
                reads_candidate(score, candidate)?.then_some(name)
            })
            .ok_or(guard_error)?;

        // A frequent admission condition for e.g. unsigned input - candidate
        // is candidate <= input. Project only onto parameters of the same
        // ordered scalar type. U256 is a struct without a > operator.
        let mut projection = String::new();
        for clause in &loop_.clauses {
            let ClauseKind::Invariant(inv) = &clause.kind else {
                continue;
            };
            let ExprKind::Binary { op, lhs, rhs, .. } = &unparen(&inv.expr).kind else {
                continue;
            };
            let (low, high) = match op {
                BinaryOp::Le => (lhs, rhs),
                BinaryOp::Ge => (rhs, lhs),
                _ => continue,
            };
            let (Some(low), Some(high)) = (variable(low), variable(high)) else {
                continue;
            };
            let bound = if low == candidate {
                high
            } else if high == candidate {
                low
            } else {
                continue;
            };
            if ordered_integer(&result.kind).is_some_and(|ty| {
                f.params
                    .iter()
                    .any(|p| p.name.name == bound && ordered_integer(&p.ty.kind) == Some(ty))
            }) {
                projection.push_str(&format!(
                    "\n    if {low} > {high} {{ {candidate} = {bound}; }}"
                ));
            }
        }
        let start = body.span.lo as usize;
        Ok(Self {
            params: f.params.clone(),
            candidate: candidate.clone(),
            target,
            guard: source[cond.span.lo as usize..cond.span.hi as usize].to_owned(),
            signature: source[f.name.span.hi as usize..result.span.hi as usize].to_owned(),
            source: source[start..body.span.hi as usize].to_owned(),
            after_decl: decl.span.hi as usize - start,
            initializer: seed.init.span.lo as usize - start..seed.init.span.hi as usize - start,
            projection,
        })
    }

    pub(super) fn strategies(&self) -> Vec<Strategy> {
        let mut proposals = vec![Strategy::Direct];
        if !self.projection.is_empty() {
            proposals.push(Strategy::Bounded);
        }
        proposals.push(Strategy::Guarded);
        proposals.push(Strategy::ColdFirst);
        proposals
    }

    pub(super) fn signature(&self, name: &str) -> String {
        format!("fn {name}{}", self.signature)
    }

    pub(super) fn body(&self, predictor: &str, strategy: Strategy) -> String {
        let args = self
            .params
            .iter()
            .map(|p| p.name.name.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let call = format!("{predictor}({args})");
        let mut body = self.source.clone();
        let c = &self.candidate;
        let hit = format!("if !({}) {{ return {c}; }}", self.guard);
        match strategy {
            Strategy::Direct | Strategy::Bounded | Strategy::Guarded => {
                // Even an immediate hit must establish every loop invariant
                // at entry. On a guarded miss, restore the original seed.
                if matches!(strategy, Strategy::Guarded) {
                    let old = &self.source[self.initializer.clone()];
                    let fallback = format!("\n    if {} {{ {c} = {old}; }}", self.guard);
                    body.insert_str(self.after_decl, &fallback);
                }
                if !matches!(strategy, Strategy::Direct) {
                    body.insert_str(self.after_decl, &self.projection);
                }
                body.replace_range(self.initializer.clone(), &call);
            }
            Strategy::ColdFirst => {
                // Avoid prediction overhead when the initial guess already
                // meets this input's threshold.
                let seed = format!("\n    {hit}\n    {c} = {call};{}", self.projection);
                body.insert_str(self.after_decl, &seed);
            }
        }
        body
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SEARCH: &str = r#"pub fn y(input: u8, target: u8) -> u8 {
    // return while = break? π
    let mut c: u8 = initial(input);
    while ((target as i16) < (score(input, c) as i16))
        invariant c <= input
        decreases input - c
    {
        c = c + 1;
    }
    return c;
}"#;

    #[test]
    fn edits_only_the_selected_seed_and_reparses_all_strategies() {
        let search = Loop::parse(SEARCH, "y").unwrap();
        assert_eq!(
            search.signature("seed"),
            "fn seed(input: u8, target: u8) -> u8"
        );
        assert_eq!(search.target, "target");
        assert_eq!(search.strategies().len(), 4);
        for strategy in search.strategies() {
            let body = search.body("seed", strategy);
            assert!(body.contains("seed(input, target)"));
            assert!(body.ends_with(&SEARCH[SEARCH.find("while ((").unwrap()..]));
            let source = format!("{} {body}", search.signature("y_fast"));
            let (_, errors) = makoto_syntax::parse_file(FileId(0), FileRole::Impl, &source);
            assert!(!errors.has_errors(), "{source}");
            match strategy {
                Strategy::Direct => assert_eq!(
                    body,
                    SEARCH[SEARCH.find('{').unwrap()..]
                        .replace("initial(input)", "seed(input, target)")
                ),
                Strategy::Bounded => assert!(body.contains("if c > input { c = input; }")),
                Strategy::Guarded => {
                    assert_eq!(body.matches("return c;").count(), 1);
                    assert_eq!(body.matches(&search.guard).count(), 2);
                    assert!(body.contains(&format!(
                        "if c > input {{ c = input; }}\n    if {} {{ c = initial(input); }}",
                        search.guard
                    )));
                }
                Strategy::ColdFirst => {
                    assert!(body.contains(&format!(
                        "initial(input);\n    if !({}) {{ return c; }}\n    c = seed(input, target);\n    if c > input",
                        search.guard
                    )));
                }
            }
        }
    }

    #[test]
    fn recognizes_arithmetic_guards_and_implicit_returns() {
        let source = SEARCH.replace("return c;", "(c)").replace(
            "((target as i16) < (score(input, c) as i16))",
            "(input as i16) - (c as i16) > (target as i16)",
        );
        let search = Loop::parse(&source, "y").unwrap();
        assert_eq!(search.target, "target");
        assert_eq!(search.candidate, "c");
    }

    #[test]
    fn projects_only_onto_the_same_ordered_integer_type() {
        for ty in ["u64", "u128", "BigInt", "BigUint"] {
            let source = format!(
                "pub fn y(input: {ty}, target: {ty}) -> {ty} {{
                    let mut c = input;
                    while c > target invariant c <= input decreases c - target {{
                        c = c - 1;
                    }}
                    c
                }}"
            );
            let search = Loop::parse(&source, "y").unwrap();
            assert_eq!(search.target, "target");
            assert_eq!(search.projection, "\n    if c > input { c = input; }");
            let mixed = source.replace(&format!("input: {ty}"), "input: u32");
            assert!(Loop::parse(&mixed, "y").unwrap().projection.is_empty());
        }
    }

    #[test]
    fn preserves_uint_comparisons_and_word_reads() {
        let source = r#"use std::uint;
            pub fn y(input: uint::U256, target: uint::U256) -> uint::U256 {
                let mut c = input;
                while uint::lt(target, objective(input, c))
                    invariant uint::value(c) <= uint::value(input)
                    decreases c.hi + c.lo
                {
                    c = target;
                }
                c
            }"#;
        for source in [
            source.to_owned(),
            source.replace("uint::", "std::uint::"),
            source
                .replace("uint::", "")
                .replace("use std::uint;", "use std::uint::{U256, lt, value};"),
            source.replace("target, objective(input, c)", "c, target"),
            source
                .replace("target: uint::U256", "target: u128")
                .replace("uint::lt(target, objective(input, c))", "c.lo > target"),
        ] {
            let search = Loop::parse(&source, "y").unwrap();
            assert_eq!(search.target, "target");
            assert!(search.projection.is_empty());
            for strategy in search.strategies() {
                let body = search.body("seed", strategy);
                assert!(body.contains(&format!("while {}", search.guard)));
                assert!(body.contains("seed(input, target)"));
                assert!(!body.contains("if c > input"));
                let output = format!("{} {body}", search.signature("y_fast"));
                let (_, errors) = makoto_syntax::parse_file(FileId(0), FileRole::Impl, &output);
                assert!(!errors.has_errors(), "{output}");
            }
        }
        for bad in [
            source.replace("uint::lt", "custom::lt"),
            source.replace("uint::lt", "lt"),
            source.replace("uint::lt", "uint::other"),
            source.replace("target, objective", "&mut target, objective"),
            source.replace("objective(input, c)", "objective(input, &mut c)"),
            source.replace("target, objective", "uint::MAX, objective"),
        ] {
            assert!(Loop::parse(&bad, "y").is_err(), "{bad}");
        }
    }

    #[test]
    fn refuses_ambiguous_guards_bindings_and_early_exits() {
        for source in [
            SEARCH.replace("return c;", "return input;"),
            SEARCH.replace("target: u8", "target: &u8"),
            SEARCH.replace("target: u8", "target: &mut u8"),
            SEARCH.replace("let mut c", "let target = 3u8; let mut c"),
            SEARCH.replace("score(input, c)", "score(input, input)"),
            SEARCH.replace("score(input, c)", "score(input, &mut c)"),
            SEARCH.replace("score(input, c)", "{ let c = 0u8; c }"),
            SEARCH.replace("target as i16", "25i16"),
            SEARCH.replace("target as i16", "target as% i16"),
            SEARCH.replace("c = c + 1;", "if c == 1 { return c; } c = c + 1;"),
            SEARCH.replace("c = c + 1;", "if c == 1 { break; } c = c + 1;"),
            SEARCH.replace("initial(input)", "{ return input; }"),
        ] {
            assert!(Loop::parse(&source, "y").is_err(), "{source}");
        }
    }
}
