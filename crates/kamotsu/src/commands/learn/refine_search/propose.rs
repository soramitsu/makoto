//! Bounded source search from the baseline alone. Parameters are typed by
//! Core. Calls are atomic and no helper or objective body is inspected.
use super::{synthesis, FnId, Program, MAX_ATTEMPTS};
use makoto_base::{FileId, Span};
use makoto_core::{ParamMode, Ty, TypeDef};
use makoto_syntax::{
    ast::{Else, Expr, ExprKind, FnItem, ItemKind, StmtKind},
    lexer::lex,
};

pub(super) struct Proposal {
    pub family: &'static str,
    pub body: String,
    pub tokens: usize,
}

fn expressions(p: &Program, ty: &Ty, args: &[(&str, &Ty)]) -> Vec<String> {
    let matching = |ty: &Ty| {
        let ty = ty.clone();
        args.iter()
            .filter_map(move |(name, t)| (**t == ty).then_some(*name))
    };
    let mut choices: Vec<_> = matching(ty).take(4).map(str::to_owned).collect();
    match ty {
        Ty::Option(t) => {
            choices.extend(matching(t).take(4).map(|arg| format!("Some({arg})")));
            choices.push("None".into());
        }
        Ty::Enum(id) => {
            let TypeDef::Enum(e) = p.ty(*id) else {
                return choices;
            };
            // Try constructors carrying the requested input before empty tags.
            for (i, variant) in e.variants.iter().enumerate().take(64) {
                let name = format!("{}::{variant}", e.name.name);
                match e.payload(i as u32) {
                    [] => (),
                    [t] => choices.extend(matching(t).take(4).map(|x| format!("{name}({x})"))),
                    fields if fields.len() <= 8 => {
                        let values: Option<Vec<_>> =
                            fields.iter().map(|t| matching(t).next()).collect();
                        if let Some(values) = values {
                            choices.push(format!("{name}({})", values.join(", ")));
                        }
                    }
                    _ => (),
                }
            }
            for (i, variant) in e.variants.iter().enumerate().take(64) {
                if e.payload(i as u32).is_empty() {
                    choices.push(format!("{}::{variant}", e.name.name));
                }
            }
        }
        Ty::Bool => {
            choices.extend(["true".into(), "false".into()]);
            choices.extend(matching(ty).take(2).map(|x| format!("!{x}")));
        }
        Ty::Int(t) if !t.is_wide() => {
            if let Some(x) = matching(ty).next() {
                for (op, bound) in [("+%", "MAX"), ("-%", "MIN")] {
                    choices.push(format!(
                        "if {x} == {t}::{bound} {{ {x} }} else {{ {x} {op} 1 }}"
                    ));
                }
            }
            choices.extend([
                "0".into(),
                "1".into(),
                format!("{t}::MAX"),
                format!("{t}::MIN"),
            ]);
        }
        Ty::Unit => choices.push("()".into()),
        _ => (),
    }
    choices
}

fn definition<'a>(module: &'a makoto_syntax::ast::File, name: &str) -> Result<&'a FnItem, String> {
    module
        .items
        .iter()
        .find_map(|node| match &node.kind {
            ItemKind::Fn(f) if f.name.name == name && f.generics.is_none() && f.body.is_some() => {
                Some(f)
            }
            _ => None,
        })
        .ok_or_else(|| format!("expected non-generic definition of {name}"))
}

pub(super) fn generate(
    source: &str,
    p: &Program,
    teacher: FnId,
    target: FnId,
) -> Result<(Span, Vec<Proposal>), String> {
    let (module, errors) =
        makoto_syntax::parse_file(FileId(0), makoto_syntax::FileRole::Impl, source);
    if errors.has_errors() {
        return Err("cannot parse implementation for synthesis".into());
    }
    let f = p.func(teacher);
    let base = definition(&module, &f.name.name)?;
    let student = definition(&module, &p.func(target).name.name)?;
    let block = base.body.as_ref().unwrap();
    if block.span.hi - block.span.lo > 65536 || block.stmts.len() > 128 {
        return Err("baseline too large for refinement synthesis".into());
    }
    let text = |s: Span| &source[s.lo as usize..s.hi as usize];
    let original = text(block.span);
    let args: Vec<_> = base
        .params
        .iter()
        .zip(&f.params)
        .map(|(x, arg)| (x.name.name.as_str(), &f.locals[arg.local.index()].ty))
        .collect();
    let mut proposals: Vec<Proposal> = vec![];
    let mut suggest = |family, at: Span, replacement: &str| {
        if proposals.len() >= MAX_ATTEMPTS || text(at) == replacement {
            return;
        }
        let mut body = original.to_owned();
        body.replace_range(
            (at.lo - block.span.lo) as usize..(at.hi - block.span.lo) as usize,
            replacement,
        );
        let body = synthesis::rename(body, base, student);
        if !proposals.iter().any(|p| p.body == body) {
            let tokens = lex(FileId(0), &body).tokens.len();
            proposals.push(Proposal {
                family,
                body,
                tokens,
            });
        }
    };
    // Remove a guarded early exit or lift its return value. In either case
    // a formerly protected call might now execute. Require fresh obligations.
    let mut exits: Vec<&Expr> = vec![];
    for stmt in &block.stmts {
        if let StmtKind::Expr(s) = &stmt.kind {
            if let ExprKind::If(g) = &s.expr.kind {
                if let Some(StmtKind::Return(Some(value))) =
                    g.then_block.stmts.last().map(|s| &s.kind)
                {
                    exits.push(value);
                    if exits.len() <= 2 {
                        suggest("remove-guard", stmt.span, "");
                        suggest(
                            "lift-return",
                            block.span,
                            &format!("{{ {} }}", text(value.span)),
                        );
                    }
                }
            }
        }
    }
    let tail = block
        .tail
        .as_deref()
        .or_else(|| match &block.stmts.last()?.kind {
            StmtKind::Return(Some(x)) => Some(x),
            _ => None,
        });
    if let Some(result) = tail {
        match &result.kind {
            ExprKind::If(g) => {
                suggest("select-branch", result.span, text(g.then_block.span));
                if let Some(Else::Block(other)) = &g.else_branch {
                    suggest("select-branch", result.span, text(other.span));
                    if let Some(value) = other.tail.as_deref() {
                        exits.push(value);
                    }
                }
                if let Some(value) = g.then_block.tail.as_deref() {
                    exits.push(value);
                }
            }
            ExprKind::Match(m) => exits.extend(m.arms.iter().map(|arm| &arm.body)),
            ExprKind::Binary { lhs, rhs, .. } => {
                suggest("project-operand", result.span, text(lhs.span));
                suggest("project-operand", result.span, text(rhs.span));
            }
            _ => (),
        }
    }
    // Change just one output leaf, retaining the guarded success paths and
    // pre-existing writes. Also try returning the expression directly.
    let choices = expressions(p, &f.ret, &args);
    let state: Vec<_> = f
        .params
        .iter()
        .zip(&args)
        .filter(|(param, _)| param.mode == ParamMode::RefMut)
        .map(|(_, (name, ty))| (*name, expressions(p, ty, &args)))
        .take(2)
        .collect();
    for i in 0..MAX_ATTEMPTS {
        if let Some(value) = choices.get(i) {
            if let Some(result) = tail {
                suggest("replace-result", result.span, value);
            }
            if !block.stmts.is_empty() {
                suggest("direct-result", block.span, &format!("{{ {value} }}"));
            }
            for exit in exits.iter().take(3) {
                suggest("replace-arm", exit.span, value);
            }
        }
        // Only modify an explicit whole-referent assignment. Keep the
        // original evaluation order of all other statements.
        for (name, options) in &state {
            if let Some(value) = options.get(i) {
                if let Some(dst) = block.stmts.iter().find_map(|s| match &s.kind {
                    StmtKind::Assign(a) if text(a.place.span) == *name => Some(a.value.span),
                    _ => None,
                }) {
                    suggest("replace-write", dst, value);
                }
            }
        }
    }
    Ok((student.body.as_ref().unwrap().span, proposals))
}
