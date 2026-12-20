// Observe the 0.1 lexer, parsed bodies, validated Core and ledger separately.
// Only data crosses into the proof generator. No program is executed.
use makoto_base::{FileId, Span};
use makoto_core::{self as core, GhostKind, GhostStmt, Program, Site, StmtKind};
use makoto_front::{check_package, Options};
use makoto_syntax::{
    ast::*,
    lexer::{lex, Kw, TokenKind},
    parse_file,
};
use makoto_validate::pretty;
use serde_json::{json, Value};
use std::io::{self, Read};

fn span(s: Span) -> [u32; 3] {
    [s.file.0, s.lo, s.hi]
}

fn assertion(a: &AssertStmt) -> Value {
    let hint = match a.hint.as_ref().map(|h| &h.kind) {
        Some(HintKind::Block(b)) => {
            let universal =
                matches!(&a.expr.expr.kind, ExprKind::Quant(q) if q.kind == QuantKind::Forall);
            json!([universal, proof(b)])
        }
        None
        | Some(
            HintKind::Auto
            | HintKind::Arith
            | HintKind::Bits
            | HintKind::Compute
            | HintKind::Unfold(_),
        ) => Value::Null,
    };
    json!(["assertion", hint])
}

fn proof_if(i: &ProofIf) -> Value {
    let no = match &i.else_branch {
        None => vec![],
        Some(ProofElse::If(other)) => vec![proof_if(other)],
        Some(ProofElse::Block(b)) => proof(b),
    };
    json!(["branch", proof(&i.then_block), no])
}

fn proof(b: &ProofBlock) -> Vec<Value> {
    use ProofStepKind as P;
    b.steps
        .iter()
        .map(|s| match &s.kind {
            P::Assert(a) => assertion(a),
            P::Assume(_) => json!(["assume", span(s.span)]),
            P::Let(_) => json!(["binding"]),
            P::Call(_) => json!(["call"]),
            P::If(i) => proof_if(i),
            P::Match(m) => json!([
                "cases",
                m.arms.iter().map(|a| proof(&a.body)).collect::<Vec<_>>()
            ]),
        })
        .collect()
}

fn conditional(i: &IfExpr) -> Value {
    let no = match &i.else_branch {
        None => vec![],
        Some(Else::Block(b)) => block(b),
        Some(Else::If(other)) => vec![conditional(other)],
    };
    json!(["branch", expr(&i.cond), block(&i.then_block), no])
}

fn operands(args: impl Iterator<Item = Value>) -> Value {
    json!(["operands", args.collect::<Vec<_>>()])
}

fn expr(e: &Expr) -> Value {
    use ExprKind as E;
    match &e.kind {
        E::Int(_)
        | E::Bool(_)
        | E::Str(_)
        | E::ByteString(_)
        | E::Unit
        | E::Path(_)
        | E::IntBound { .. }
        | E::OptionNone
        | E::Unreachable
        | E::Result
        | E::SelfValue
        | E::SeqEmpty => json!(["operands", []]),
        E::Call(c) => operands(c.args.iter().map(|a| expr(&a.expr))),
        E::Array(xs) => operands(xs.iter().map(expr)),
        E::StructLit(s) => operands(
            s.fields
                .iter()
                .map(|f| expr(&f.value))
                .chain(s.base.iter().map(|e| expr(e))),
        ),
        E::If(i) => conditional(i),
        E::Match(m) => json!([
            "cases",
            expr(&m.scrutinee),
            m.arms.iter().map(|a| [expr(&a.body)]).collect::<Vec<_>>()
        ]),
        E::Block(b) => json!(["block", block(b)]),
        E::Binary {
            op: op @ (BinaryOp::And | BinaryOp::Or),
            lhs,
            rhs,
            ..
        } => json!(["shortCircuit", *op == BinaryOp::And, expr(lhs), expr(rhs)]),
        E::Index { base, index }
        | E::Repeat {
            elem: base,
            len: index,
        }
        | E::Binary {
            lhs: base,
            rhs: index,
            ..
        }
        | E::SeqPush { base, value: index }
        | E::SeqConcat { base, other: index } => json!(["operands", [expr(base), expr(index)]]),
        E::Paren(x)
        | E::OptionSome(x)
        | E::Old(x)
        | E::Len(x)
        | E::Field { base: x, .. }
        | E::Unary { operand: x, .. }
        | E::Cast { expr: x, .. } => json!(["operands", [expr(x)]]),
        E::SeqUpdate { base, index, value }
        | E::SeqSubrange {
            base,
            lo: index,
            hi: value,
        } => json!(["operands", [expr(base), expr(index), expr(value)]]),
        E::Chain { first, rest } => operands(
            std::iter::once(expr(first)).chain(rest.iter().map(|link| expr(&link.operand))),
        ),
        E::Quant(q) => expr(&q.body),
        E::Tuple(_)
        | E::TupleField { .. }
        | E::MethodCall(_)
        | E::Try(_)
        | E::Closure(_)
        | E::Deref(_)
        | E::View(_)
        | E::Subslice { .. } => panic!("0.2 expression in 0.1 input"),
    }
}

fn block(b: &Block) -> Vec<Value> {
    use makoto_syntax::ast::StmtKind as S;
    b.stmts
        .iter()
        .map(|s| match &s.kind {
            S::Assume(_) => json!(["assume", span(s.span)]),
            S::Assert(a) => assertion(a),
            S::Proof(p) => json!(["proof", proof(p)]),
            S::Let(l) => expr(&l.init),
            S::GhostLet(_) => json!(["operands", []]),
            S::Expr(e) => expr(&e.expr),
            S::Assign(a) => json!(["operands", [expr(&a.place), expr(&a.value)]]),
            S::Return(e) => operands(e.iter().map(expr)),
            S::While(w) => json!(["loop", expr(&w.cond), block(&w.body)]),
            S::Loop(_) | S::For(_) | S::Break(_) | S::Continue(_) | S::LetPattern(_) => {
                panic!("0.2 statement in 0.1 input")
            }
        })
        .chain(b.tail.iter().map(|x| expr(x)))
        .collect()
}

fn syntax(file: FileId, name: &str, text: &str) -> Value {
    let (role, module) = FileRole::from_path(name).unwrap();
    let tokens = lex(file, text);
    assert!(!tokens.diags.has_errors());
    let keywords: Vec<_> = tokens
        .tokens
        .iter()
        .filter_map(|t| match &t.kind {
            TokenKind::Kw(k @ (Kw::Axiom | Kw::Assume)) => Some(json!([k.as_str(), span(t.span)])),
            _ => None,
        })
        .collect();
    let (parsed, diags) = parse_file(file, role, text);
    assert!(
        !diags.has_errors() && makoto_syntax::profile::constructs_beyond_0_1(&parsed).is_empty()
    );
    let items: Vec<_> = parsed
        .items
        .iter()
        .map(|i| match &i.kind {
            ItemKind::Mod(m) => json!(["module", m.name.name]),
            ItemKind::Fn(f) => json!(["function", f.name.name, f.body.as_ref().map(block)]),
            ItemKind::Lemma(l) => json!(["lemma", l.name.name, proof(l.body.as_ref().unwrap())]),
            ItemKind::Axiom(a) => json!(["axiomDecl", a.name.name, span(i.span)]),
            ItemKind::SpecFn(_)
            | ItemKind::Struct(_)
            | ItemKind::Enum(_)
            | ItemKind::TypeAlias(_)
            | ItemKind::Const(_)
            | ItemKind::Example(_)
            | ItemKind::Use(_) => json!(["other"]),
            ItemKind::Trait(_) | ItemKind::Impl(_) => panic!("0.2 declaration in 0.1 input"),
        })
        .collect();
    json!({"path": name, "module": module, "items": items, "keywords": keywords})
}

// Independently number every statement (including statements without an
// assumption) and retain the owner, full span and proposition of each site.
struct Walk<'a> {
    program: &'a Program,
    locals: &'a [core::LocalDecl],
    next: u32,
    found: Vec<Value>,
}

impl Walk<'_> {
    fn position(&mut self, site: Site) {
        assert_eq!(site.0, self.next);
        self.next += 1;
    }

    fn ghost(&mut self, k: &GhostKind, site: Site, loc: Span) {
        match k {
            GhostKind::Assume { prop } => self.found.push(json!([
                site.0,
                span(loc),
                pretty::spec(self.program, self.locals, prop)
            ])),
            GhostKind::AssertBy { steps, .. } | GhostKind::AssertForall { steps, .. } => {
                self.steps(steps)
            }
            GhostKind::If {
                then_steps,
                else_steps,
                ..
            } => {
                self.steps(then_steps);
                self.steps(else_steps);
            }
            GhostKind::Match { arms, .. } => {
                for arm in arms {
                    self.steps(&arm.steps);
                }
            }
            GhostKind::Assert { .. } | GhostKind::Let { .. } | GhostKind::LemmaCall { .. } => {}
        }
    }

    fn steps(&mut self, steps: &[GhostStmt]) {
        for step in steps {
            self.position(step.site);
            self.ghost(&step.kind, step.site, step.span);
        }
    }

    fn body(&mut self, body: &[core::Stmt]) {
        for stmt in body {
            self.position(stmt.site);
            match &stmt.kind {
                StmtKind::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    self.body(then_block);
                    self.body(else_block);
                }
                StmtKind::Switch { arms, .. } => {
                    for arm in arms {
                        self.body(&arm.body);
                    }
                }
                StmtKind::While { head, body, .. } => {
                    self.body(head);
                    self.body(body);
                }
                StmtKind::Ghost(k) => self.ghost(k, stmt.site, stmt.span),
                StmtKind::Let { .. }
                | StmtKind::BoundsCheck { .. }
                | StmtKind::Assign { .. }
                | StmtKind::Call { .. }
                | StmtKind::Return { .. }
                | StmtKind::Unreachable
                | StmtKind::Break { .. }
                | StmtKind::Continue { .. }
                | StmtKind::VariantCheck { .. }
                | StmtKind::RangeCheck { .. }
                | StmtKind::Drop { .. }
                | StmtKind::Spawn { .. }
                | StmtKind::WithLock { .. } => {}
            }
        }
    }
}

fn observe(files: &[(String, String)]) -> Value {
    let input: Vec<_> = files
        .iter()
        .map(|(p, s)| (p.as_str(), s.as_bytes()))
        .collect();
    let options = Options {
        package: "ledger-check".into(),
        granted: None,
    };
    let front = check_package(&input, &options)
        .unwrap_or_else(|d| panic!("{}", d.render(&makoto_front::source_map(&input))));
    let parsed: Vec<_> = front
        .source_map
        .files()
        .map(|(file, src)| syntax(file, &src.path, &src.text))
        .collect();
    let p = &front.program;
    let mut items = vec![];
    for l in &p.lemmas {
        let mut walk = Walk {
            program: p,
            locals: &l.locals,
            next: 0,
            found: vec![],
        };
        if let Some(body) = &l.body {
            walk.steps(body);
            items.push(json!(["lemma", l.name.to_string(), walk.found]));
        } else {
            let clauses = |cs: &[core::Clause]| {
                cs.iter()
                    .map(|c| pretty::spec(p, &l.locals, &c.prop))
                    .collect::<Vec<_>>()
                    .join("; ")
            };
            let statement = format!(
                "{} {}: requires [{}] ensures [{}]",
                Kw::Axiom.as_str(),
                l.name,
                clauses(&l.requires),
                clauses(&l.ensures)
            );
            items.push(json!([
                "axiomDecl",
                l.name.to_string(),
                span(l.span),
                statement
            ]));
        }
    }
    for f in &p.fns {
        if f.intrinsic.is_some() {
            assert!(f.body.is_none());
            continue;
        }
        let mut walk = Walk {
            program: p,
            locals: &f.locals,
            next: 0,
            found: vec![],
        };
        walk.body(f.body.as_ref().unwrap());
        items.push(json!(["function", f.name.to_string(), walk.found]));
    }
    let ledger: Vec<_> = ukehi::enumerate(p)
        .unwrap()
        .ledger
        .iter()
        .map(|e| {
            json!({
                "kind": e.kind.as_str(), "id": e.id, "range": span(e.span),
                "span": front.source_map.location(e.span), "statement": e.statement
            })
        })
        .collect();
    json!({"files": parsed, "core": items, "ledger": ledger})
}

fn main() {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let files: Vec<(String, String)> = serde_json::from_str(&input).unwrap();
    println!("{}", observe(&files));
}
