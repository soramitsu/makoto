//! Recursive-descent parser with precedence climbing (`kotowari/01-language.md` §2).
//!
//! Error handling: a diagnostic that leaves the parser unable to continue the current
//! construct returns [`Fatal`], which unwinds to the nearest statement (or proof step) or
//! item, where the parser skips to a synchronisation point and continues. Diagnostics that do
//! not disturb the parse (a clause on the wrong item, `result` in the wrong place, a
//! construct outside 0.1 that has an obvious extent, …) are reported and parsing goes on, so
//! that one file yields every independent error.

use crate::ast::*;
use crate::codes::{self, Unsupported};
use crate::lexer::{self, Comment, CommentKind, Kw as K, Punct as P, Token, TokenKind as T};
use makoto_base::{Diagnostics, FileId, Span};

/// Everything the parser produces. `tokens` is the token list as consumed by the parser,
/// i.e. with every `>>`, `>=` and `>>=` that closed a type argument list split into its
/// characters (ch. 01 §1); Misogi walks it alongside the tree.
pub(crate) struct Parsed {
    pub file: File,
    pub tokens: Vec<Token>,
    pub comments: Vec<Comment>,
    pub diags: Diagnostics,
}

/// Parse one file. `role == None` disables the file-role checks (used by Misogi, which
/// formats any syntactically valid file).
pub(crate) fn parse(file: FileId, role: Option<FileRole>, src: &str) -> Parsed {
    let lexed = lexer::lex(file, src);
    let mut p = Parser {
        src,
        file,
        role,
        toks: lexed.tokens,
        comments: lexed.comments,
        pos: 0,
        diags: lexed.diags,
        allow_result: false,
        in_old: false,
        allow_self: false,
        depth: 0,
        last_hi: 0,
        splits: Vec::new(),
    };
    let items = p.items();
    let ast = File {
        role: role.unwrap_or(FileRole::Impl),
        items,
        span: Span::new(file, 0, src.len() as u32),
    };
    // Deterministic order: by position, then code (ch. 05 §10); exact duplicates dropped.
    let mut v = p.diags.into_vec();
    v.sort_by(|a, b| {
        (a.span.file, a.span.lo).cmp(&(b.span.file, b.span.lo)).then_with(|| a.code.cmp(&b.code))
    });
    v.dedup();
    let mut diags = Diagnostics::new();
    for d in v {
        diags.push(d);
    }
    // The token list as consumed: every `>` split off a `>>`, `>=` or `>>=` goes back in
    // front of the remainder it was split from.
    let mut tokens = Vec::with_capacity(p.toks.len() + p.splits.len());
    let mut splits = p.splits.into_iter().peekable();
    for (i, t) in p.toks.into_iter().enumerate() {
        while let Some((_, gt)) = splits.next_if(|(at, _)| *at == i) {
            tokens.push(gt);
        }
        tokens.push(t);
    }
    Parsed { file: ast, tokens, comments: p.comments, diags }
}

/// The current construct cannot be continued; its diagnostic has been reported.
#[derive(Debug)]
struct Fatal;

type PResult<T> = Result<T, Fatal>;

/// The context in which an expression is parsed (ch. 01 §2.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Exec,
    /// A call argument in an executable context: specification-only syntax is accepted and
    /// left to the front end, which knows the formal's mode.
    Neutral,
    Spec,
}

/// Mode and the restrictions of ch. 01 §2.4 and §2.1 (quantifier bars).
#[derive(Clone, Copy, Debug)]
struct Ctx {
    mode: Mode,
    /// Struct literals disallowed in undelimited position.
    no_struct: bool,
    /// A single `|` ends the expression (upper endpoint of a bounded binder).
    no_bar: bool,
}

impl Ctx {
    fn new(mode: Mode) -> Ctx {
        Ctx { mode, no_struct: false, no_bar: false }
    }

    /// Inside a delimiter: the restrictions are lifted.
    fn lifted(self) -> Ctx {
        Ctx::new(self.mode)
    }
}

/// Where a type is written; decides whether a reference type is legal and how it is rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TyPos {
    ExecParam,
    SpecParam,
    Return,
    SpecReturn,
    Field,
    Let,
    Alias,
    Const,
    Binder,
    Cast,
    /// Nested inside another type.
    Inner,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ClauseOwner {
    Fn,
    SpecFn,
    Lemma,
    Axiom,
    Loop,
}

impl ClauseOwner {
    fn allows(self, k: K) -> bool {
        match self {
            ClauseOwner::Fn => matches!(k, K::Requires | K::Ensures | K::Decreases | K::Uses),
            ClauseOwner::SpecFn => matches!(k, K::Requires | K::Decreases),
            ClauseOwner::Lemma => matches!(k, K::Requires | K::Ensures | K::Decreases),
            ClauseOwner::Axiom => matches!(k, K::Requires | K::Ensures),
            ClauseOwner::Loop => matches!(k, K::Invariant | K::Decreases),
        }
    }

    fn describe(self) -> &'static str {
        match self {
            ClauseOwner::Fn => "an exec function",
            ClauseOwner::SpecFn => "a spec fn",
            ClauseOwner::Lemma => "a lemma",
            ClauseOwner::Axiom => "an axiom",
            ClauseOwner::Loop => "a loop",
        }
    }
}

enum StmtOrTail {
    Stmt(Stmt),
    Tail(Expr),
}

const FUTURE_EFFECTS: &[&str] = &["alloc", "fs", "net", "time", "rand", "env", "thread", "ffi", "hw"];

struct Parser<'s> {
    src: &'s str,
    file: FileId,
    role: Option<FileRole>,
    toks: Vec<Token>,
    comments: Vec<Comment>,
    pos: usize,
    diags: Diagnostics,
    /// `result` is legal here (the `ensures` clause of an exec `fn`).
    allow_result: bool,
    /// Inside `old(…)`.
    in_old: bool,
    /// `self` is legal here (a refinement predicate).
    allow_self: bool,
    /// Current nesting depth, bounded by [`MAX_NESTING`].
    depth: usize,
    /// The end of the last consumed token.
    last_hi: u32,
    /// The `>` tokens split off the token at an index (see `expect_type_close`), in order.
    splits: Vec<(usize, Token)>,
}

/// The deepest nesting the parser accepts, counting each nested expression, type and block one
/// level and each operator of an operator, cast or postfix chain one level. It bounds the depth
/// of every tree the parser returns, so that the recursive passes over it (here and in the
/// front end) stay within a small stack: in a debug build, parsing, printing and formatting a
/// tree of maximal depth fit in the 2 MiB stack of a spawned thread with room to spare.
const MAX_NESTING: usize = 64;

impl<'s> Parser<'s> {
    // =========================================================================================
    // Token access
    // =========================================================================================

    fn kind(&self) -> &T {
        &self.toks[self.pos].kind
    }

    fn kind_at(&self, n: usize) -> &T {
        let i = (self.pos + n).min(self.toks.len() - 1);
        &self.toks[i].kind
    }

    fn span(&self) -> Span {
        self.toks[self.pos].span
    }

    fn prev_hi(&self) -> u32 {
        self.last_hi
    }

    /// The span from `lo` to the end of the last consumed token.
    fn sp(&self, lo: u32) -> Span {
        Span::new(self.file, lo, self.prev_hi().max(lo))
    }

    fn text(&self, span: Span) -> String {
        self.src[span.lo as usize..span.hi as usize].to_string()
    }

    fn is_punct(&self, p: P) -> bool {
        matches!(self.kind(), T::Punct(q) if *q == p)
    }

    fn is_punct_at(&self, n: usize, p: P) -> bool {
        matches!(self.kind_at(n), T::Punct(q) if *q == p)
    }

    fn is_kw(&self, k: K) -> bool {
        matches!(self.kind(), T::Kw(q) if *q == k)
    }

    fn is_kw_at(&self, n: usize, k: K) -> bool {
        matches!(self.kind_at(n), T::Kw(q) if *q == k)
    }

    fn at_eof(&self) -> bool {
        matches!(self.kind(), T::Eof)
    }

    fn bump(&mut self) -> Span {
        let s = self.span();
        if !self.at_eof() {
            self.advance();
        }
        s
    }

    /// Consume the current token, which is not the end of the file.
    fn advance(&mut self) {
        self.last_hi = self.toks[self.pos].span.hi;
        self.pos += 1;
    }

    fn eat_punct(&mut self, p: P) -> Option<Span> {
        if self.is_punct(p) {
            Some(self.bump())
        } else {
            None
        }
    }

    fn eat_kw(&mut self, k: K) -> Option<Span> {
        if self.is_kw(k) {
            Some(self.bump())
        } else {
            None
        }
    }

    fn expect_punct(&mut self, p: P) -> PResult<Span> {
        match self.eat_punct(p) {
            Some(s) => Ok(s),
            None => Err(self.unexpected(&format!("`{}`", p.as_str()))),
        }
    }

    fn expect_kw(&mut self, k: K) -> PResult<Span> {
        match self.eat_kw(k) {
            Some(s) => Ok(s),
            None => Err(self.unexpected(&format!("`{}`", k.as_str()))),
        }
    }

    fn ident(&mut self, what: &str) -> PResult<Ident> {
        if let T::Ident(name) = self.kind() {
            let name = name.clone();
            let span = self.bump();
            return Ok(Ident { name, span });
        }
        if self.is_kw(K::Underscore) {
            return Err(self.err(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                format!("expected {what}; `_` is not a name"),
            ));
        }
        Err(self.unexpected(what))
    }

    fn describe(&self, i: usize) -> String {
        let t = &self.toks[i];
        match &t.kind {
            T::Ident(n) => format!("identifier `{n}`"),
            T::Kw(k) => format!("keyword `{}`", k.as_str()),
            T::Int(_) => format!("integer literal `{}`", self.text(t.span)),
            T::Str(_) => "a string literal".to_string(),
            T::ByteString(_) => "a byte string literal".to_string(),
            T::Punct(p) => format!("`{}`", p.as_str()),
            T::Error => "an invalid token".to_string(),
            T::Eof => "end of file".to_string(),
        }
    }

    /// Report `expected <what>, found <current token>` (unless the current token is an error
    /// token, which is already diagnosed) and return [`Fatal`].
    fn unexpected(&mut self, what: &str) -> Fatal {
        if !matches!(self.kind(), T::Error) {
            let found = self.describe(self.pos);
            self.diags.error(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                format!("expected {what}, found {found}"),
            );
        }
        Fatal
    }

    fn err(&mut self, code: &str, span: Span, msg: impl Into<String>) -> Fatal {
        self.diags.error(code, span, msg);
        Fatal
    }

    fn report(&mut self, code: &str, span: Span, msg: impl Into<String>) {
        self.diags.error(code, span, msg);
    }

    fn report_unsupported(&mut self, u: Unsupported, span: Span) {
        self.diags.error(u.code(), span, u.message());
    }

    fn unsupported(&mut self, u: Unsupported, span: Span) -> Fatal {
        self.report_unsupported(u, span);
        Fatal
    }

    /// Run `f` one nesting level deeper, refusing input nested beyond [`MAX_NESTING`].
    fn nested<R>(&mut self, f: impl FnOnce(&mut Self) -> PResult<R>) -> PResult<R> {
        if self.depth >= MAX_NESTING {
            return Err(self.too_deep());
        }
        self.depth += 1;
        let r = f(self);
        self.depth -= 1;
        r
    }

    fn too_deep(&mut self) -> Fatal {
        let msg = format!(
            "nesting deeper than {MAX_NESTING} levels (an implementation limit: each nested \
             expression, block or type counts one level, and so does each operator of a chain)"
        );
        self.err(codes::TOO_DEEP, self.span(), msg)
    }

    /// Report a specification-only construct in an executable context (non-fatal).
    fn spec_only(&mut self, ctx: Ctx, span: Span, what: &str) {
        if ctx.mode == Mode::Exec {
            self.report(
                codes::SPEC_ONLY_IN_EXEC,
                span,
                format!("{what} only exist in specification contexts"),
            );
        }
    }

    /// Split a `>>`, `>=` or `>>=` that closes a type argument list (ch. 01 §1): the first
    /// `>` is consumed and the remainder stays in the token stream as the current token.
    fn expect_type_close(&mut self) -> PResult<Span> {
        let span = self.span();
        let rest = match self.kind() {
            T::Punct(P::Gt) => {
                self.advance();
                return Ok(span);
            }
            T::Punct(P::Shr) => P::Gt,
            T::Punct(P::Ge) => P::Eq,
            T::Punct(P::ShrAssign) => P::Ge,
            _ => return Err(self.unexpected("`>`")),
        };
        let first = Span::new(span.file, span.lo, span.lo + 1);
        let second = Span::new(span.file, span.lo + 1, span.hi);
        self.splits.push((self.pos, Token { kind: T::Punct(P::Gt), span: first }));
        self.toks[self.pos] = Token { kind: T::Punct(rest), span: second };
        self.last_hi = first.hi;
        Ok(first)
    }

    /// The trailing run of `///` comments in the gap before token `i`, if nothing but
    /// whitespace separates them from the token.
    fn docs_before(&self, i: usize) -> Vec<(Span, String)> {
        let lo = if i == 0 { 0 } else { self.toks[i - 1].span.hi };
        let hi = self.toks[i].span.lo;
        let start = self.comments.partition_point(|c| c.span.lo < lo);
        let end = self.comments.partition_point(|c| c.span.lo < hi);
        let gap = &self.comments[start..end];
        let mut k = gap.len();
        while k > 0 && gap[k - 1].kind == CommentKind::Doc {
            k -= 1;
        }
        gap[k..]
            .iter()
            .map(|c| {
                let text = &self.src[c.span.lo as usize + 3..c.span.hi as usize];
                (c.span, text.trim_end().to_string())
            })
            .collect()
    }

    fn at_item_start(&self) -> bool {
        let item_kw = |k: &T| {
            matches!(
                k,
                T::Kw(
                    K::Fn
                        | K::Spec
                        | K::Lemma
                        | K::Axiom
                        | K::Example
                        | K::Struct
                        | K::Enum
                        | K::Type
                        | K::Const
                        | K::Use
                        | K::Mod
                        | K::Impl
                        | K::Trait
                        | K::Extern
                        | K::Trusted
                        | K::Partial
                )
            )
        };
        match self.kind() {
            T::Kw(K::Pub) => item_kw(self.kind_at(1)),
            T::Punct(P::Hash) => self.is_punct_at(1, P::LBracket),
            k => item_kw(k),
        }
    }

    // =========================================================================================
    // Items
    // =========================================================================================

    fn items(&mut self) -> Vec<Item> {
        let mut items = Vec::new();
        let mut recovering = false;
        while !self.at_eof() {
            if recovering {
                if !self.at_item_start() {
                    self.advance();
                    continue;
                }
                recovering = false;
            }
            let start = self.pos;
            match self.item() {
                Ok(Some(item)) => items.push(item),
                Ok(None) => {}
                Err(Fatal) => {
                    recovering = true;
                    if self.pos == start && !self.at_eof() {
                        self.advance();
                    }
                }
            }
        }
        items
    }

    /// Skip an unsupported item: up to and including its first `;` or balanced `{ … }`.
    fn skip_item_body(&mut self) {
        while !self.at_eof() {
            if self.eat_punct(P::Semi).is_some() {
                return;
            }
            if self.is_punct(P::LBrace) {
                let mut depth = 0usize;
                while !self.at_eof() {
                    match self.kind() {
                        T::Punct(P::LBrace) => depth += 1,
                        T::Punct(P::RBrace) => {
                            depth -= 1;
                            if depth == 0 {
                                self.advance();
                                return;
                            }
                        }
                        _ => {}
                    }
                    self.advance();
                }
                return;
            }
            self.advance();
        }
    }

    fn item(&mut self) -> PResult<Option<Item>> {
        let lo = self.span().lo;
        let mut docs = self.docs_before(self.pos);
        let mut attrs = Vec::new();
        while self.is_punct(P::Hash) {
            attrs.push(self.attr()?);
            docs.extend(self.docs_before(self.pos));
        }
        let vis = match self.eat_kw(K::Pub) {
            Some(s) => Visibility::Pub(s),
            None => Visibility::Private,
        };
        let kind = match self.kind().clone() {
            T::Kw(K::Fn) => ItemKind::Fn(self.fn_item()?),
            T::Kw(K::Spec) => ItemKind::SpecFn(self.spec_fn_item()?),
            T::Kw(K::Lemma) => ItemKind::Lemma(self.lemma_item()?),
            T::Kw(K::Axiom) => ItemKind::Axiom(self.axiom_item()?),
            T::Kw(K::Struct) => ItemKind::Struct(self.struct_item()?),
            T::Kw(K::Enum) => ItemKind::Enum(self.enum_item()?),
            T::Kw(K::Type) => ItemKind::TypeAlias(self.type_alias_item()?),
            T::Kw(K::Const) => ItemKind::Const(self.const_item()?),
            T::Kw(k @ (K::Example | K::Use | K::Mod)) => {
                if let Some(a) = attrs.first() {
                    let span = a.span;
                    self.report(
                        codes::MODIFIER_NOT_ALLOWED,
                        span,
                        format!("attributes are not allowed on `{}` items", k.as_str()),
                    );
                }
                if let Visibility::Pub(s) = vis {
                    if k == K::Use {
                        self.report_unsupported(Unsupported::ReExports, s);
                    } else {
                        self.report(
                            codes::MODIFIER_NOT_ALLOWED,
                            s,
                            format!("`pub` is not allowed on `{}` items", k.as_str()),
                        );
                    }
                }
                match k {
                    K::Example => ItemKind::Example(self.example_item()?),
                    K::Use => ItemKind::Use(self.use_item()?),
                    _ => match self.mod_item()? {
                        Some(m) => ItemKind::Mod(m),
                        None => return Ok(None),
                    },
                }
            }
            T::Kw(k @ (K::Impl | K::Trait | K::Extern)) => {
                let u = match k {
                    K::Impl => Unsupported::Methods,
                    K::Trait => Unsupported::Traits,
                    _ => Unsupported::ExternFn,
                };
                let span = self.span();
                self.report_unsupported(u, span);
                self.skip_item_body();
                return Ok(None);
            }
            T::Kw(K::Trusted) => return Err(self.unsupported(Unsupported::TrustedFn, self.span())),
            T::Kw(K::Partial) => return Err(self.unsupported(Unsupported::PartialFn, self.span())),
            T::Ident(n) if n == "macro_rules" && self.is_punct_at(1, P::Bang) => {
                let span = self.span();
                self.report_unsupported(Unsupported::Macros, span);
                self.skip_item_body();
                return Ok(None);
            }
            _ => {
                if !matches!(self.kind(), T::Error) {
                    let found = self.describe(self.pos);
                    let span = self.span();
                    self.report(codes::EXPECTED_ITEM, span, format!("expected an item, found {found}"));
                }
                return Err(Fatal);
            }
        };
        let span = self.sp(lo);
        let doc = match (docs.first(), docs.last()) {
            (Some(first), Some(last)) => Some(DocComment {
                span: first.0.to(last.0),
                lines: docs.iter().map(|(_, t)| t.clone()).collect(),
            }),
            _ => None,
        };
        let item = Item { doc, attrs, vis, kind, span };
        self.check_attrs(&item);
        self.check_role(&item);
        Ok(Some(item))
    }

    /// `Attr ::= '#' '[' Ident ( '(' Ident ( ',' Ident )* ')' )? ']'`.
    fn attr(&mut self) -> PResult<Attr> {
        let lo = self.expect_punct(P::Hash)?.lo;
        self.expect_punct(P::LBracket)?;
        let name = self.ident("an attribute name")?;
        let mut args = Vec::new();
        if self.eat_punct(P::LParen).is_some() {
            loop {
                args.push(self.ident("an identifier")?);
                if self.eat_punct(P::Comma).is_none() {
                    break;
                }
            }
            self.expect_punct(P::RParen)?;
        }
        self.expect_punct(P::RBracket)?;
        Ok(Attr { name, args, span: self.sp(lo) })
    }

    /// Check each supported attribute's arguments, item kind and uniqueness (ch. 01 §7).
    fn check_attrs(&mut self, item: &Item) {
        if matches!(item.kind, ItemKind::Example(_) | ItemKind::Use(_) | ItemKind::Mod(_)) {
            return; // already reported
        }
        for (i, a) in item.attrs.iter().enumerate() {
            let msg = match a.name.name.as_str() {
                "test" if !a.args.is_empty() => Some("`#[test]` takes no arguments".to_string()),
                "test" if !matches!(item.kind, ItemKind::Fn(_)) => {
                    Some("`#[test]` applies only to exec functions".to_string())
                }
                "inline" if a.args.len() != 1 || a.args[0].name != "always" => {
                    Some("expected `#[inline(always)]`".to_string())
                }
                "inline" if !matches!(&item.kind, ItemKind::Fn(f) if f.body.is_some()) => {
                    Some("`#[inline(always)]` applies only to exec function definitions".to_string())
                }
                "derive" if a.args.len() != 1 || a.args[0].name != "Copy" => {
                    Some("the only derive is `#[derive(Copy)]`".to_string())
                }
                "derive" if !matches!(item.kind, ItemKind::Struct(_)) => {
                    Some("`#[derive(Copy)]` applies only to structs".to_string())
                }
                "test" | "inline" | "derive" => None,
                other => Some(format!(
                    "unknown attribute `{other}`; expected `#[derive(Copy)]`, `#[test]` or `#[inline(always)]`"
                )),
            };
            let msg = msg.or_else(|| {
                item.attrs[..i]
                    .iter()
                    .any(|b| b.name.name == a.name.name)
                    .then(|| format!("duplicate attribute `{}`", a.name.name))
            });
            if let Some(msg) = msg {
                self.report(codes::BAD_ATTRIBUTE, a.span, msg);
            }
        }
    }

    /// ch. 02 §10.1: the items each file role may contain.
    fn check_role(&mut self, item: &Item) {
        let Some(role) = self.role else { return };
        let head = item.kind.name().map_or(item.span, |n| n.span);
        let kw = item.kind.keyword();
        match (&item.kind, role) {
            (ItemKind::Fn(f), FileRole::Impl) if f.body.is_none() => self.report(
                codes::FN_BODY_ROLE,
                head,
                "a function without a body is a contract declaration, which belongs in the \
                 module's .spec.mkt file",
            ),
            (ItemKind::Fn(f), FileRole::Spec) if f.body.is_some() => self.report(
                codes::FN_BODY_ROLE,
                head,
                "a .spec.mkt file declares contracts only; the function body belongs in the \
                 module's .mkt file",
            ),
            (
                ItemKind::Fn(_)
                | ItemKind::SpecFn(_)
                | ItemKind::TypeAlias(_)
                | ItemKind::Struct(_)
                | ItemKind::Enum(_)
                | ItemKind::Const(_)
                | ItemKind::Use(_)
                | ItemKind::Example(_),
                FileRole::Spec,
            ) => {}
            (_, FileRole::Spec) => self.report(
                codes::ITEM_NOT_ALLOWED_IN_ROLE,
                head,
                format!("`{kw}` items are not allowed in a .spec.mkt file"),
            ),
            (ItemKind::Lemma(_) | ItemKind::Axiom(_) | ItemKind::SpecFn(_) | ItemKind::Use(_), FileRole::Proof) => {}
            (_, FileRole::Proof) => self.report(
                codes::ITEM_NOT_ALLOWED_IN_ROLE,
                head,
                format!(
                    "`{kw}` items are not allowed in a .proof.mkt file (only `lemma`, `axiom`, \
                     `spec fn` and `use`)"
                ),
            ),
            (_, FileRole::Impl) => {}
        }
    }

    fn no_generics(&mut self) -> PResult<()> {
        if self.is_punct(P::Lt) {
            return Err(self.unsupported(Unsupported::Generics, self.span()));
        }
        Ok(())
    }

    /// `Fn ::= 'fn' Ident '(' Params? ')' ( '->' Type )? FnClause* ( Block | ';' )`.
    fn fn_item(&mut self) -> PResult<FnItem> {
        self.expect_kw(K::Fn)?;
        let name = self.ident("a function name")?;
        self.no_generics()?;
        let params = self.params(TyPos::ExecParam)?;
        let ret = match self.eat_punct(P::Arrow) {
            Some(_) => Some(self.ty(TyPos::Return)?),
            None => None,
        };
        let clauses = self.clauses(ClauseOwner::Fn)?;
        let body = if self.is_punct(P::LBrace) {
            Some(self.fn_body()?)
        } else if self.eat_punct(P::Semi).is_some() {
            None
        } else {
            return Err(self.unexpected("a clause, `{` or `;`"));
        };
        Ok(FnItem { name, params, ret, clauses, body })
    }

    fn fn_body(&mut self) -> PResult<Block> {
        self.allow_result = false;
        self.in_old = false;
        self.allow_self = false;
        self.exec_block(Mode::Exec)
    }

    /// `SpecFn ::= 'spec' 'fn' Ident '(' Params? ')' '->' Type SpecFnClause* SpecBlock`.
    fn spec_fn_item(&mut self) -> PResult<SpecFnItem> {
        self.expect_kw(K::Spec)?;
        self.expect_kw(K::Fn)?;
        let name = self.ident("a spec function name")?;
        self.no_generics()?;
        let params = self.params(TyPos::SpecParam)?;
        if !self.is_punct(P::Arrow) {
            return Err(self.unexpected("`->` and the result type of the spec fn"));
        }
        self.bump();
        let ret = self.ty(TyPos::SpecReturn)?;
        let clauses = self.clauses(ClauseOwner::SpecFn)?;
        if !self.is_punct(P::LBrace) {
            return Err(self.unexpected("a clause or the `{` of the spec fn body"));
        }
        let body = self.spec_root(|p| {
            let lo = p.span().lo;
            let b = p.spec_block()?;
            Ok(Expr { kind: ExprKind::Block(b), span: p.sp(lo) })
        })?;
        Ok(SpecFnItem { name, params, ret, clauses, body })
    }

    /// `Lemma ::= 'lemma' Ident '(' Params? ')' LemmaClause* ProofBlock`.
    fn lemma_item(&mut self) -> PResult<LemmaItem> {
        self.expect_kw(K::Lemma)?;
        let name = self.ident("a lemma name")?;
        self.no_generics()?;
        let params = self.params(TyPos::SpecParam)?;
        if self.is_punct(P::Arrow) {
            return Err(self.err(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                "a lemma has no return value; state its conclusion with `ensures`",
            ));
        }
        let clauses = self.clauses(ClauseOwner::Lemma)?;
        if !self.is_punct(P::LBrace) {
            return Err(self.unexpected("a clause or the `{` of the lemma body"));
        }
        let body = self.proof_block()?;
        Ok(LemmaItem { name, params, clauses, body })
    }

    /// `Axiom ::= 'axiom' Ident '(' Params? ')' AxiomClause* ';'`.
    fn axiom_item(&mut self) -> PResult<AxiomItem> {
        self.expect_kw(K::Axiom)?;
        let name = self.ident("an axiom name")?;
        self.no_generics()?;
        let params = self.params(TyPos::SpecParam)?;
        let clauses = self.clauses(ClauseOwner::Axiom)?;
        if self.is_punct(P::LBrace) {
            return Err(self.err(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                "an axiom has no body; end it with `;` (or make it a `lemma` and prove it)",
            ));
        }
        self.expect_punct(P::Semi)?;
        Ok(AxiomItem { name, params, clauses })
    }

    /// `'(' Params? ')'`, `Params ::= Param ( ',' Param )* ','?`.
    fn params(&mut self, pos: TyPos) -> PResult<Vec<Param>> {
        self.expect_punct(P::LParen)?;
        let mut params = Vec::new();
        while !self.is_punct(P::RParen) {
            params.push(self.param(pos)?);
            if self.eat_punct(P::Comma).is_none() {
                break;
            }
        }
        self.expect_punct(P::RParen)?;
        Ok(params)
    }

    /// `Param ::= 'ghost'? Ident ':' Type`.
    fn param(&mut self, pos: TyPos) -> PResult<Param> {
        let lo = self.span().lo;
        let self_param = self.is_kw(K::SelfValue)
            || (self.is_punct(P::And)
                && (self.is_kw_at(1, K::SelfValue)
                    || (self.is_kw_at(1, K::Mut) && self.is_kw_at(2, K::SelfValue))));
        if self_param {
            return Err(self.unsupported(Unsupported::Methods, self.span()));
        }
        if self.is_kw(K::Mut) {
            return Err(self.err(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                "parameters are immutable bindings; to change an owned argument, move it into a \
                 `let mut`",
            ));
        }
        if self.is_punct(P::LParen) {
            return Err(self.unsupported(Unsupported::Tuples, self.span()));
        }
        let ghost = self.eat_kw(K::Ghost);
        let name = self.ident("a parameter name")?;
        self.expect_punct(P::Colon)?;
        let ty = self.ty(pos)?;
        Ok(Param { ghost, name, ty, span: self.sp(lo) })
    }

    /// `FnClause* | SpecFnClause* | LemmaClause* | AxiomClause* | LoopClause*`: any clause is
    /// parsed; one the owner does not take is reported.
    fn clauses(&mut self, owner: ClauseOwner) -> PResult<Vec<Clause>> {
        let mut out = Vec::new();
        let mut seen_uses = false;
        let mut seen_decreases = false;
        loop {
            let kw = match self.kind() {
                T::Kw(k @ (K::Requires | K::Ensures | K::Decreases | K::Uses | K::Invariant)) => *k,
                _ => break,
            };
            let kw_span = self.bump();
            if !owner.allows(kw) {
                self.report(
                    codes::CLAUSE_NOT_ALLOWED,
                    kw_span,
                    format!("{} takes no `{}` clause", owner.describe(), kw.as_str()),
                );
            }
            let kind = match kw {
                K::Requires => ClauseKind::Requires(self.clause_expr(false)?),
                K::Ensures => ClauseKind::Ensures(self.clause_expr(owner == ClauseOwner::Fn)?),
                K::Invariant => ClauseKind::Invariant(self.clause_expr(false)?),
                K::Decreases => {
                    if seen_decreases {
                        self.report(
                            codes::DUPLICATE_CLAUSE,
                            kw_span,
                            "at most one `decreases` clause; write one tuple `decreases a, b`",
                        );
                    }
                    seen_decreases = true;
                    let mut measures = vec![self.clause_expr(false)?];
                    while self.eat_punct(P::Comma).is_some() {
                        measures.push(self.clause_expr(false)?);
                    }
                    ClauseKind::Decreases(measures)
                }
                _ => {
                    if seen_uses {
                        self.report(
                            codes::DUPLICATE_CLAUSE,
                            kw_span,
                            "at most one `uses` clause; list all effects in it",
                        );
                    }
                    seen_uses = true;
                    let mut effects: Vec<Ident> = Vec::new();
                    loop {
                        let e = self.ident("an effect name")?;
                        if FUTURE_EFFECTS.contains(&e.name.as_str()) {
                            let msg = format!("not supported in 0.1: effect `{}`", e.name);
                            self.report(Unsupported::Effect.code(), e.span, msg);
                        } else if e.name != "io" {
                            self.report(
                                codes::BAD_EFFECT,
                                e.span,
                                format!("unknown effect `{}`; the only effect in 0.1 is `io`", e.name),
                            );
                        }
                        if effects.iter().any(|x| x.name == e.name) {
                            self.report(codes::BAD_EFFECT, e.span, format!("duplicate effect `{}`", e.name));
                        }
                        effects.push(e);
                        if self.eat_punct(P::Comma).is_none() {
                            break;
                        }
                    }
                    ClauseKind::Uses(effects)
                }
            };
            out.push(Clause { kind, span: self.sp(kw_span.lo) });
        }
        Ok(out)
    }

    /// A clause operand: one complete specification expression with struct literals
    /// disallowed in undelimited position (ch. 01 §2.4).
    fn clause_expr(&mut self, allow_result: bool) -> PResult<SpecExpr> {
        if self.is_punct(P::LBrace) {
            return Err(self.err(
                codes::BLOCK_CONDITION,
                self.span(),
                "a block used as a clause operand must be parenthesised",
            ));
        }
        let saved = self.allow_result;
        self.allow_result = allow_result;
        let r = self.spec_root(|p| p.expr(Ctx { mode: Mode::Spec, no_struct: true, no_bar: false }));
        self.allow_result = saved;
        r
    }

    /// Parse the root of a specification context. `in_old` is reset; `allow_result` and
    /// `allow_self` are whatever the caller set.
    fn spec_root(&mut self, f: impl FnOnce(&mut Self) -> PResult<Expr>) -> PResult<SpecExpr> {
        let saved = self.in_old;
        self.in_old = false;
        let r = f(self);
        self.in_old = saved;
        Ok(SpecExpr { expr: r? })
    }

    /// A specification root in a statement position: `result` and `self` are not legal.
    fn stmt_spec_root(&mut self, no_struct: bool) -> PResult<SpecExpr> {
        let saved = (self.allow_result, self.allow_self);
        self.allow_result = false;
        self.allow_self = false;
        let r = self.spec_root(|p| p.expr(Ctx { mode: Mode::Spec, no_struct, no_bar: false }));
        (self.allow_result, self.allow_self) = saved;
        r
    }

    /// `Struct ::= 'struct' Ident '{' ( Field ( ',' Field )* ','? )? '}'`.
    fn struct_item(&mut self) -> PResult<StructItem> {
        self.expect_kw(K::Struct)?;
        let name = self.ident("a struct name")?;
        self.no_generics()?;
        if self.is_punct(P::LParen) {
            return Err(self.unsupported(Unsupported::Tuples, self.span()));
        }
        if self.is_punct(P::Semi) {
            return Err(self.err(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                "expected `{`; a struct without fields is written `struct S {}`",
            ));
        }
        self.expect_punct(P::LBrace)?;
        let mut fields = Vec::new();
        while !self.is_punct(P::RBrace) {
            let lo = self.span().lo;
            let vis = match self.eat_kw(K::Pub) {
                Some(s) => Visibility::Pub(s),
                None => Visibility::Private,
            };
            let name = self.ident("a field name")?;
            self.expect_punct(P::Colon)?;
            let ty = self.ty(TyPos::Field)?;
            fields.push(FieldDecl { vis, name, ty, span: self.sp(lo) });
            if self.eat_punct(P::Comma).is_none() {
                break;
            }
        }
        self.expect_punct(P::RBrace)?;
        Ok(StructItem { name, fields })
    }

    /// `Enum ::= 'enum' Ident '{' Ident ( ',' Ident )* ','? '}'`.
    fn enum_item(&mut self) -> PResult<EnumItem> {
        self.expect_kw(K::Enum)?;
        let name = self.ident("an enum name")?;
        self.no_generics()?;
        let open = self.expect_punct(P::LBrace)?;
        let mut variants = Vec::new();
        while !self.is_punct(P::RBrace) {
            let v = self.ident("a variant name")?;
            if self.is_punct(P::LParen) || self.is_punct(P::LBrace) {
                return Err(self.unsupported(Unsupported::EnumPayloads, self.span()));
            }
            if self.is_punct(P::Eq) {
                return Err(self.err(
                    codes::UNEXPECTED_TOKEN,
                    self.span(),
                    "explicit discriminants are not part of 0.1",
                ));
            }
            variants.push(v);
            if self.eat_punct(P::Comma).is_none() {
                break;
            }
        }
        let close = self.expect_punct(P::RBrace)?;
        if variants.is_empty() {
            self.report(codes::EMPTY_ENUM, open.to(close), "an enum needs at least one variant");
        }
        Ok(EnumItem { name, variants })
    }

    /// `TypeAlias ::= 'type' Ident '=' Type ( 'where' SpecExpr )? ';'`.
    fn type_alias_item(&mut self) -> PResult<TypeAliasItem> {
        self.expect_kw(K::Type)?;
        let name = self.ident("a type name")?;
        self.no_generics()?;
        self.expect_punct(P::Eq)?;
        let ty = self.ty(TyPos::Alias)?;
        let refinement = match self.eat_kw(K::Where) {
            Some(_) => {
                let saved = (self.allow_result, self.allow_self);
                self.allow_result = false;
                self.allow_self = true;
                let r = self.spec_root(|p| p.expr(Ctx::new(Mode::Spec)));
                (self.allow_result, self.allow_self) = saved;
                Some(r?)
            }
            None => None,
        };
        self.expect_punct(P::Semi)?;
        Ok(TypeAliasItem { name, ty, refinement })
    }

    /// `Const ::= 'const' Ident ':' Type '=' Expr ';'`.
    fn const_item(&mut self) -> PResult<ConstItem> {
        self.expect_kw(K::Const)?;
        let name = self.ident("a constant name")?;
        self.expect_punct(P::Colon)?;
        let ty = self.ty(TyPos::Const)?;
        self.expect_punct(P::Eq)?;
        let value = self.expr(Ctx::new(Mode::Exec))?;
        self.expect_punct(P::Semi)?;
        Ok(ConstItem { name, ty, value })
    }

    /// `Example ::= 'example' Path '(' ( ExArg ( ',' ExArg )* ','? )? ')'
    ///              ( ( '==' | '!=' ) SpecExpr )? ';'`.
    fn example_item(&mut self) -> PResult<ExampleItem> {
        self.expect_kw(K::Example)?;
        let callee = self.path()?;
        self.expect_punct(P::LParen)?;
        let mut args = Vec::new();
        while !self.is_punct(P::RParen) {
            let lo = self.span().lo;
            let before = self.stmt_spec_root(false)?;
            let after = match self.eat_punct(P::FatArrow) {
                Some(_) => Some(self.stmt_spec_root(false)?),
                None => None,
            };
            args.push(ExampleArg { before, after, span: self.sp(lo) });
            if self.eat_punct(P::Comma).is_none() {
                break;
            }
        }
        self.expect_punct(P::RParen)?;
        let cmp = match self.kind() {
            T::Punct(P::EqEq) => Some(ExampleCmp::Eq),
            T::Punct(P::Ne) => Some(ExampleCmp::Ne),
            _ => None,
        };
        let outcome = match cmp {
            Some(cmp) => {
                let cmp_span = self.bump();
                let value = self.stmt_spec_root(false)?;
                Some(ExampleOutcome { cmp, cmp_span, value })
            }
            None => None,
        };
        self.expect_punct(P::Semi)?;
        Ok(ExampleItem { callee, args, outcome })
    }

    /// `Use ::= 'use' Ident '::' Ident ';'`.
    fn use_item(&mut self) -> PResult<UseItem> {
        self.expect_kw(K::Use)?;
        let module = self.ident("a module name")?;
        if !self.is_punct(P::ColonColon) {
            return Err(self.unexpected("`::`; `use` imports one item: `use module::item;`"));
        }
        self.bump();
        if !matches!(self.kind(), T::Ident(_)) {
            return Err(self.unexpected("an item name; `use` imports one item: `use module::item;`"));
        }
        let name = self.ident("an item name")?;
        if self.is_punct(P::ColonColon) {
            return Err(self.unsupported(Unsupported::NestedModules, self.span()));
        }
        self.expect_punct(P::Semi)?;
        Ok(UseItem { module, name })
    }

    /// `Mod ::= 'mod' Ident ';'`; `mod m { … }` is a nested module (skipped, `None`).
    fn mod_item(&mut self) -> PResult<Option<ModItem>> {
        self.expect_kw(K::Mod)?;
        let name = self.ident("a module name")?;
        if self.is_punct(P::LBrace) {
            let span = self.span();
            self.report_unsupported(Unsupported::NestedModules, span);
            self.skip_item_body();
            return Ok(None);
        }
        self.expect_punct(P::Semi)?;
        Ok(Some(ModItem { name }))
    }

    /// `Path ::= Ident ( '::' Ident )?`.
    fn path(&mut self) -> PResult<Path> {
        let first = self.ident("a name")?;
        if self.is_punct(P::ColonColon) && matches!(self.kind_at(1), T::Ident(_)) {
            self.bump();
            let name = self.ident("a name")?;
            if self.is_punct(P::ColonColon) && matches!(self.kind_at(1), T::Ident(_)) {
                return Err(self.unsupported(Unsupported::NestedModules, self.span()));
            }
            let span = first.span.to(name.span);
            return Ok(Path { prefix: Some(first), name, span });
        }
        let span = first.span;
        Ok(Path { prefix: None, name: first, span })
    }

    // =========================================================================================
    // Types
    // =========================================================================================

    fn ty(&mut self, pos: TyPos) -> PResult<Type> {
        self.nested(|p| p.ty_inner(pos))
    }

    fn ty_inner(&mut self, pos: TyPos) -> PResult<Type> {
        let lo = self.span().lo;
        let kind = match self.kind().clone() {
            T::Kw(K::Bool) => {
                self.bump();
                TypeKind::Bool
            }
            T::Kw(k) if k.int_type().is_some() => {
                self.bump();
                TypeKind::Int(k.int_type().expect("checked"))
            }
            T::Kw(K::Int) => {
                self.bump();
                TypeKind::MathInt
            }
            T::Kw(K::Nat) => {
                self.bump();
                TypeKind::Nat
            }
            T::Kw(k @ (K::OptionTy | K::SeqTy)) => {
                self.bump();
                if !self.is_punct(P::Lt) {
                    return Err(self.unexpected(&format!("`<` after `{}`", k.as_str())));
                }
                self.bump();
                let inner = Box::new(self.ty(TyPos::Inner)?);
                self.expect_type_close()?;
                if k == K::OptionTy {
                    TypeKind::Option(inner)
                } else {
                    TypeKind::Seq(inner)
                }
            }
            T::Punct(P::LParen) => {
                self.bump();
                if self.eat_punct(P::RParen).is_some() {
                    TypeKind::Unit
                } else {
                    let _ = self.ty(TyPos::Inner)?;
                    if self.is_punct(P::Comma) {
                        return Err(self.unsupported(Unsupported::Tuples, self.span()));
                    }
                    return Err(self.err(
                        codes::UNEXPECTED_TOKEN,
                        self.sp(lo),
                        "parenthesised types are not part of the 0.1 grammar",
                    ));
                }
            }
            T::Punct(P::LBracket) => {
                self.bump();
                let elem = Box::new(self.ty(TyPos::Inner)?);
                if self.eat_punct(P::Semi).is_some() {
                    let len = Box::new(self.expr(Ctx::new(Mode::Exec))?);
                    self.expect_punct(P::RBracket)?;
                    TypeKind::Array { elem, len }
                } else if self.is_punct(P::RBracket) {
                    return Err(self.err(
                        codes::MISPLACED_REFERENCE_TYPE,
                        self.sp(lo),
                        "a slice type is only allowed behind a reference: `&[T]` or `&mut [T]`",
                    ));
                } else {
                    return Err(self.unexpected("`;` or `]`"));
                }
            }
            T::Punct(P::And) => {
                let amp = self.bump();
                self.check_ref_pos(pos, amp);
                let mutable = self.eat_kw(K::Mut).is_some();
                if self.is_punct(P::LBracket) {
                    let lb = self.bump();
                    let elem = Box::new(self.ty(TyPos::Inner)?);
                    if self.eat_punct(P::Semi).is_some() {
                        let len = Box::new(self.expr(Ctx::new(Mode::Exec))?);
                        self.expect_punct(P::RBracket)?;
                        let array = Type { kind: TypeKind::Array { elem, len }, span: self.sp(lb.lo) };
                        TypeKind::Ref { mutable, referent: Box::new(array) }
                    } else {
                        self.expect_punct(P::RBracket)?;
                        TypeKind::SliceRef { mutable, elem }
                    }
                } else {
                    TypeKind::Ref { mutable, referent: Box::new(self.ty(TyPos::Inner)?) }
                }
            }
            T::Punct(P::AndAnd) => {
                return Err(self.unsupported(Unsupported::StoredReferences, self.span()))
            }
            // `*const`, `fn`, `impl` and `trait` also start items: consume them so that recovery
            // does not resume at them.
            T::Punct(P::Star) => {
                let s = self.bump();
                if self.eat_kw(K::Const).is_none() {
                    self.eat_kw(K::Mut);
                }
                return Err(self.unsupported(Unsupported::RawPointers, s));
            }
            T::Kw(K::Fn) => {
                let s = self.bump();
                return Err(self.unsupported(Unsupported::Closures, s));
            }
            T::Kw(K::Impl | K::Trait) => {
                let s = self.bump();
                return Err(self.unsupported(Unsupported::Traits, s));
            }
            T::Kw(K::Str) => return Err(self.unsupported(Unsupported::StringValues, self.span())),
            T::Kw(K::Char) => return Err(self.unsupported(Unsupported::CharType, self.span())),
            T::Kw(K::F32 | K::F64) => {
                return Err(self.unsupported(Unsupported::FloatingPoint, self.span()))
            }
            T::Kw(K::Isize | K::I128 | K::U128) => {
                return Err(self.unsupported(Unsupported::WideIntegers, self.span()))
            }
            T::Ident(name) => {
                let path = self.path()?;
                if pos != TyPos::Cast && self.is_punct(P::Lt) {
                    let u = match name.as_str() {
                        "Result" => Unsupported::ResultType,
                        "Box" | "Vec" | "String" => Unsupported::HeapAllocation,
                        _ => Unsupported::Generics,
                    };
                    return Err(self.unsupported(u, self.span()));
                }
                TypeKind::Path(path)
            }
            _ => return Err(self.unexpected("a type")),
        };
        Ok(Type { kind, span: self.sp(lo) })
    }

    /// A reference type is legal only as the outermost type of an exec function parameter
    /// (ch. 01 §3, §4.3 rule 1).
    fn check_ref_pos(&mut self, pos: TyPos, amp: Span) {
        match pos {
            TyPos::ExecParam => {}
            TyPos::Let => self.report_unsupported(Unsupported::LocalReferences, amp),
            TyPos::Return | TyPos::Field | TyPos::Alias | TyPos::Const | TyPos::Inner => {
                self.report_unsupported(Unsupported::StoredReferences, amp)
            }
            TyPos::SpecParam | TyPos::SpecReturn | TyPos::Binder | TyPos::Cast => self.report(
                codes::MISPLACED_REFERENCE_TYPE,
                amp,
                "reference types are only allowed as the type of an exec function parameter; a \
                 spec function or lemma that observes an array or slice takes a `Seq<T>`",
            ),
        }
    }

    // =========================================================================================
    // Blocks and statements
    // =========================================================================================

    /// A block in the given mode: an executable block, or a spec block in `Mode::Spec`.
    fn block_of(&mut self, mode: Mode) -> PResult<Block> {
        match mode {
            Mode::Spec => self.spec_block(),
            _ => self.exec_block(mode),
        }
    }

    /// `Block ::= '{' Stmt* Expr? '}'`.
    fn exec_block(&mut self, mode: Mode) -> PResult<Block> {
        self.nested(|p| p.exec_block_inner(mode))
    }

    fn exec_block_inner(&mut self, mode: Mode) -> PResult<Block> {
        let lo = self.expect_punct(P::LBrace)?.lo;
        let mut stmts = Vec::new();
        let mut tail = None;
        loop {
            if self.is_punct(P::RBrace) {
                break;
            }
            // An item attribute normally marks a recovery boundary for a missing brace.
            let loop_attr = self.is_punct(P::Hash)
                && self.is_punct_at(1, P::LBracket)
                && matches!(self.kind_at(2), T::Ident(name) if name == "unroll");
            if self.at_eof() || (self.at_item_start() && !loop_attr) {
                return Err(self.unexpected("`}`"));
            }
            let start = self.pos;
            match self.stmt(mode) {
                Ok(StmtOrTail::Stmt(s)) => stmts.push(s),
                Ok(StmtOrTail::Tail(e)) => {
                    tail = Some(Box::new(e));
                    break;
                }
                Err(Fatal) => self.recover_stmt(start),
            }
        }
        self.expect_punct(P::RBrace)?;
        Ok(Block { stmts, tail, span: self.sp(lo) })
    }

    /// `SpecBlock ::= '{' ( 'let' Ident ( ':' Type )? '=' SpecExpr ';' )* SpecExpr '}'`.
    fn spec_block(&mut self) -> PResult<Block> {
        self.nested(|p| p.spec_block_inner())
    }

    fn spec_block_inner(&mut self) -> PResult<Block> {
        let lo = self.expect_punct(P::LBrace)?.lo;
        let mut stmts = Vec::new();
        while self.is_kw(K::Let) {
            let slo = self.span().lo;
            self.bump();
            if let Some(m) = self.eat_kw(K::Mut) {
                self.report(codes::BAD_SPEC_BLOCK, m, "specification bindings are immutable");
            }
            let name = self.ident("a variable name")?;
            let ty = match self.eat_punct(P::Colon) {
                Some(_) => Some(self.ty(TyPos::Binder)?),
                None => None,
            };
            self.expect_punct(P::Eq)?;
            let init = self.expr(Ctx::new(Mode::Spec))?;
            self.expect_punct(P::Semi)?;
            stmts.push(Stmt {
                kind: StmtKind::Let(LetStmt { mutable: None, name, ty, init }),
                span: self.sp(slo),
            });
        }
        if self.is_punct(P::RBrace) {
            return Err(self.err(
                codes::BAD_SPEC_BLOCK,
                self.span(),
                "a specification block ends with an expression (its value)",
            ));
        }
        if let T::Kw(
            k @ (K::Ghost
            | K::While
            | K::Return
            | K::Assert
            | K::Assume
            | K::Proof
            | K::Loop
            | K::For
            | K::Break
            | K::Continue),
        ) = self.kind()
        {
            let msg = format!(
                "`{}` is not allowed in a specification block, which holds only `let` bindings and \
                 a final expression",
                k.as_str()
            );
            return Err(self.err(codes::BAD_SPEC_BLOCK, self.span(), msg));
        }
        let tail = self.expr(Ctx::new(Mode::Spec))?;
        if self.is_punct(P::Semi) {
            return Err(self.err(
                codes::BAD_SPEC_BLOCK,
                self.span(),
                "a specification block ends with its value, without `;`",
            ));
        }
        if self.is_punct(P::Eq) || self.at_assign_op() {
            return Err(self.err(
                codes::BAD_SPEC_BLOCK,
                self.span(),
                "assignment is not allowed in a specification",
            ));
        }
        self.expect_punct(P::RBrace)?;
        Ok(Block { stmts, tail: Some(Box::new(tail)), span: self.sp(lo) })
    }

    /// Skip the rest of a statement after a fatal error: up to and including the next `;` at
    /// the statement's own bracket depth, or up to the end of a block that closes it, or up to
    /// the `}` of the enclosing block (not consumed). Always makes progress unless at `}` or
    /// the end of the file.
    fn recover_stmt(&mut self, start: usize) {
        let mut depth: usize = 0;
        for t in &self.toks[start..self.pos] {
            match t.kind {
                T::Punct(P::LBrace | P::LParen | P::LBracket) => depth += 1,
                T::Punct(P::RBrace | P::RParen | P::RBracket) => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
        let begin = self.pos;
        loop {
            match self.kind() {
                T::Eof => break,
                T::Punct(P::LBrace | P::LParen | P::LBracket) => {
                    depth += 1;
                    self.advance();
                }
                T::Punct(P::RBrace) => {
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                    self.advance();
                    if depth == 0 && !self.is_kw(K::Else) {
                        // A statement ending in a block (not continued by `else`), possibly
                        // followed by its `;`.
                        let _ = self.eat_punct(P::Semi);
                        break;
                    }
                }
                T::Punct(P::RParen | P::RBracket) => {
                    depth = depth.saturating_sub(1);
                    self.advance();
                }
                T::Punct(P::Semi) if depth == 0 => {
                    self.advance();
                    break;
                }
                _ if depth == 0 && self.at_item_start() => break,
                _ => self.advance(),
            }
        }
        if self.pos == begin && self.pos == start && !self.at_eof() && !self.is_punct(P::RBrace) && !self.at_item_start() {
            self.advance();
        }
    }

    fn stmt(&mut self, mode: Mode) -> PResult<StmtOrTail> {
        let lo = self.span().lo;
        let kind = match self.kind() {
            T::Kw(K::Let) => StmtKind::Let(self.let_stmt(mode)?),
            T::Kw(K::Ghost) => StmtKind::GhostLet(self.ghost_let()?),
            T::Kw(K::While) => StmtKind::While(self.while_stmt(mode, false)?),
            T::Punct(P::Hash) => {
                let attr = self.attr()?;
                if attr.name.name != "unroll" || !attr.args.is_empty() || !self.is_kw(K::While) {
                    return Err(self.err(
                        codes::BAD_ATTRIBUTE,
                        attr.span,
                        "expected one `#[unroll]` immediately before `while`",
                    ));
                }
                StmtKind::While(self.while_stmt(mode, true)?)
            }
            T::Kw(K::Return) => {
                self.bump();
                let value = if self.is_punct(P::Semi) || self.is_punct(P::RBrace) {
                    None
                } else {
                    Some(self.expr(Ctx::new(mode))?)
                };
                self.semi()?;
                StmtKind::Return(value)
            }
            T::Kw(K::Assert) => StmtKind::Assert(self.assert_stmt()?),
            T::Kw(K::Assume) => StmtKind::Assume(self.assume_stmt()?),
            T::Kw(K::Proof) => {
                self.bump();
                StmtKind::Proof(self.proof_block()?)
            }
            T::Kw(K::Loop) => return Err(self.unsupported(Unsupported::LoopLoops, self.span())),
            T::Kw(K::For) => return Err(self.unsupported(Unsupported::ForLoops, self.span())),
            T::Kw(K::Break) => return Err(self.unsupported(Unsupported::Break, self.span())),
            T::Kw(K::Continue) => return Err(self.unsupported(Unsupported::Continue, self.span())),
            T::Punct(P::Semi) => {
                return Err(self.err(
                    codes::UNEXPECTED_TOKEN,
                    self.span(),
                    "expected a statement, found `;` (empty statements do not exist)",
                ))
            }
            _ => match self.expr_stmt(mode)? {
                StmtOrTail::Tail(e) => return Ok(StmtOrTail::Tail(e)),
                StmtOrTail::Stmt(s) => s.kind,
            },
        };
        Ok(StmtOrTail::Stmt(Stmt { kind, span: self.sp(lo) }))
    }

    /// An expression statement, an assignment, or the tail of a block (ch. 01 §2.3).
    fn expr_stmt(&mut self, mode: Mode) -> PResult<StmtOrTail> {
        let lo = self.span().lo;
        let e = self.expr(Ctx::new(mode))?;
        let kind = if let Some(op) = self.assign_op() {
            let op_span = self.bump();
            self.check_assign_place(&e);
            if self.is_punct(P::And) {
                let span = self.span();
                self.report_unsupported(Unsupported::LocalReferences, span);
            }
            let value = self.expr(Ctx::new(mode))?;
            self.semi()?;
            StmtKind::Assign(AssignStmt { place: e, op, op_span, value })
        } else if self.eat_punct(P::Semi).is_some() {
            StmtKind::Expr(ExprStmt { expr: e, semi: true })
        } else if self.is_punct(P::RBrace) {
            return Ok(StmtOrTail::Tail(e));
        } else if matches!(e.kind, ExprKind::If(_) | ExprKind::Match(_) | ExprKind::Block(_)) {
            // A complete block-like expression in a non-final position may omit `;`.
            StmtKind::Expr(ExprStmt { expr: e, semi: false })
        } else {
            self.semi()?;
            StmtKind::Expr(ExprStmt { expr: e, semi: false })
        };
        Ok(StmtOrTail::Stmt(Stmt { kind, span: self.sp(lo) }))
    }

    /// A required `;`. When it is missing at the end of a line, report it and continue as if
    /// it were there; otherwise the statement cannot be delimited and the error is fatal.
    fn semi(&mut self) -> PResult<()> {
        if self.eat_punct(P::Semi).is_some() {
            return Ok(());
        }
        let prev = self.prev_hi() as usize;
        let next = self.span().lo as usize;
        let line_break = self.src.get(prev..next).is_some_and(|s| s.contains('\n'));
        if line_break && !matches!(self.kind(), T::Error) {
            let at = Span::new(self.file, prev as u32, prev as u32);
            self.report(codes::MISSING_SEMICOLON, at, "expected `;` after this statement");
            return Ok(());
        }
        Err(self.unexpected("`;`"))
    }

    fn assign_op(&self) -> Option<AssignOp> {
        Some(match self.kind() {
            T::Punct(P::Eq) => AssignOp::Assign,
            T::Punct(P::PlusAssign) => AssignOp::Add,
            T::Punct(P::MinusAssign) => AssignOp::Sub,
            T::Punct(P::StarAssign) => AssignOp::Mul,
            T::Punct(P::SlashAssign) => AssignOp::Div,
            T::Punct(P::PercentAssign) => AssignOp::Rem,
            T::Punct(P::AndAssign) => AssignOp::BitAnd,
            T::Punct(P::OrAssign) => AssignOp::BitOr,
            T::Punct(P::CaretAssign) => AssignOp::BitXor,
            T::Punct(P::ShlAssign) => AssignOp::Shl,
            T::Punct(P::ShrAssign) => AssignOp::Shr,
            _ => return None,
        })
    }

    fn at_assign_op(&self) -> bool {
        self.assign_op().is_some()
    }

    /// The left operand of an assignment: a path followed by field selections and indexing.
    fn check_assign_place(&mut self, e: &Expr) {
        fn is_place(e: &Expr) -> bool {
            match &e.kind {
                ExprKind::Path(_) => true,
                ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => is_place(base),
                _ => false,
            }
        }
        if !is_place(e) {
            self.report(
                codes::NOT_A_PLACE,
                e.span,
                "the left operand of an assignment must be a place: a variable followed by field \
                 selections and indexing",
            );
        }
    }

    /// The operand of a borrow: a path followed by field selections (ch. 01 §4.3 rule 3).
    fn check_borrow_place(&mut self, e: &Expr) {
        if matches!(&e.kind, ExprKind::Call(call) if call.is_scratch_bytes()) { return; }
        fn walk(e: &Expr) -> Result<(), bool> {
            match &e.kind {
                ExprKind::Path(_) => Ok(()),
                ExprKind::Field { base, .. } => walk(base),
                ExprKind::Index { .. } => Err(true),
                _ => Err(false),
            }
        }
        match walk(e) {
            Ok(()) => {}
            Err(true) => self.report_unsupported(Unsupported::ElementBorrows, e.span),
            Err(false) => self.report(
                codes::NOT_A_PLACE,
                e.span,
                "the operand of a borrow must be a place: a variable followed by field selections",
            ),
        }
    }

    fn binding_name(&mut self) -> PResult<Ident> {
        if self.is_punct(P::LParen) {
            return Err(self.unsupported(Unsupported::Tuples, self.span()));
        }
        self.ident("a variable name")
    }

    /// `'let' 'mut'? Ident ( ':' Type )? '=' Expr ';'`.
    fn let_stmt(&mut self, mode: Mode) -> PResult<LetStmt> {
        self.expect_kw(K::Let)?;
        let mutable = self.eat_kw(K::Mut);
        let name = self.binding_name()?;
        let ty = match self.eat_punct(P::Colon) {
            Some(_) => Some(self.ty(TyPos::Let)?),
            None => None,
        };
        self.let_eq()?;
        if self.is_punct(P::And) || self.is_punct(P::AndAnd) {
            return Err(self.unsupported(Unsupported::LocalReferences, self.span()));
        }
        let init = self.expr(Ctx::new(mode))?;
        self.semi()?;
        Ok(LetStmt { mutable, name, ty, init })
    }

    fn let_eq(&mut self) -> PResult<()> {
        if self.is_punct(P::Semi) {
            return Err(self.err(
                codes::LET_WITHOUT_INIT,
                self.span(),
                "a `let` binding needs an initializer: `let x = e;`",
            ));
        }
        self.expect_punct(P::Eq)?;
        Ok(())
    }

    /// `'ghost' 'let' Ident ( ':' Type )? '=' SpecExpr ';'`.
    fn ghost_let(&mut self) -> PResult<GhostLetStmt> {
        self.expect_kw(K::Ghost)?;
        if !self.is_kw(K::Let) {
            return Err(self.unexpected("`let` after `ghost`"));
        }
        self.bump();
        if let Some(m) = self.eat_kw(K::Mut) {
            self.report(codes::IMMUTABLE_GHOST, m, "ghost variables are immutable");
        }
        let name = self.binding_name()?;
        let ty = match self.eat_punct(P::Colon) {
            Some(_) => Some(self.ty(TyPos::Let)?),
            None => None,
        };
        self.let_eq()?;
        let init = self.stmt_spec_root(false)?;
        self.semi()?;
        Ok(GhostLetStmt { name, ty, init })
    }

    /// `While ::= 'while' Cond LoopClause* Block`.
    fn while_stmt(&mut self, mode: Mode, unroll: bool) -> PResult<WhileStmt> {
        self.expect_kw(K::While)?;
        let cond = self.cond(mode)?;
        let saved = self.allow_result;
        self.allow_result = false;
        let clauses = self.clauses(ClauseOwner::Loop);
        self.allow_result = saved;
        let clauses = clauses?;
        if !self.is_punct(P::LBrace) {
            return Err(self.unexpected("`invariant`, `decreases` or the `{` of the loop body"));
        }
        let body = self.exec_block(mode)?;
        Ok(WhileStmt { unroll, cond, clauses, body })
    }

    /// `Cond ::= Expr` with struct literals disallowed in undelimited position (ch. 01 §2.4).
    fn cond(&mut self, mode: Mode) -> PResult<Expr> {
        if self.is_punct(P::LBrace) {
            return Err(self.err(
                codes::BLOCK_CONDITION,
                self.span(),
                "a block used as a condition must be parenthesised",
            ));
        }
        self.expr(Ctx { mode, no_struct: true, no_bar: false })
    }

    /// `'assert' SpecExpr ( 'by' Hint )? ';'`.
    fn assert_stmt(&mut self) -> PResult<AssertStmt> {
        self.expect_kw(K::Assert)?;
        let expr = self.stmt_spec_root(false)?;
        let hint = match self.eat_kw(K::By) {
            Some(_) => Some(self.hint()?),
            None => None,
        };
        self.semi()?;
        Ok(AssertStmt { expr, hint })
    }

    /// `'assume' SpecExpr ';'`.
    fn assume_stmt(&mut self) -> PResult<SpecExpr> {
        self.expect_kw(K::Assume)?;
        let e = self.stmt_spec_root(false)?;
        self.semi()?;
        Ok(e)
    }

    /// `Hint ::= 'auto' | 'arith' | 'bits' | 'compute' | 'unfold' '(' Path ( ',' Path )* ')'
    ///         | ProofBlock`.
    fn hint(&mut self) -> PResult<Hint> {
        let lo = self.span().lo;
        let kind = match self.kind().clone() {
            T::Ident(n) => match n.as_str() {
                "auto" | "arith" | "bits" | "compute" => {
                    self.bump();
                    match n.as_str() {
                        "auto" => HintKind::Auto,
                        "arith" => HintKind::Arith,
                        "bits" => HintKind::Bits,
                        _ => HintKind::Compute,
                    }
                }
                "unfold" => {
                    self.bump();
                    self.expect_punct(P::LParen)?;
                    let mut paths = vec![self.path()?];
                    while self.eat_punct(P::Comma).is_some() {
                        paths.push(self.path()?);
                    }
                    self.expect_punct(P::RParen)?;
                    HintKind::Unfold(paths)
                }
                other => {
                    let msg = format!(
                        "unknown hint `{other}`; expected `auto`, `arith`, `bits`, `compute`, \
                         `unfold(…)` or a proof block"
                    );
                    return Err(self.err(codes::UNKNOWN_HINT, self.span(), msg));
                }
            },
            T::Punct(P::LBrace) => HintKind::Block(self.proof_block()?),
            _ => {
                return Err(self.err(
                    codes::UNKNOWN_HINT,
                    self.span(),
                    "expected a hint after `by`: `auto`, `arith`, `bits`, `compute`, `unfold(…)` \
                     or a proof block",
                ))
            }
        };
        Ok(Hint { kind, span: self.sp(lo) })
    }

    // =========================================================================================
    // Proof blocks
    // =========================================================================================

    /// `ProofBlock ::= '{' ProofStep* '}'`.
    fn proof_block(&mut self) -> PResult<ProofBlock> {
        self.nested(|p| p.proof_block_inner())
    }

    fn proof_block_inner(&mut self) -> PResult<ProofBlock> {
        let lo = self.expect_punct(P::LBrace)?.lo;
        let saved = (self.allow_result, self.allow_self);
        self.allow_result = false;
        self.allow_self = false;
        let mut steps = Vec::new();
        let mut result = Ok(());
        while !self.is_punct(P::RBrace) {
            if self.at_eof() || self.at_item_start() {
                result = Err(self.unexpected("`}`"));
                break;
            }
            let start = self.pos;
            match self.proof_step() {
                Ok(s) => steps.push(s),
                Err(Fatal) => self.recover_stmt(start),
            }
        }
        (self.allow_result, self.allow_self) = saved;
        result?;
        self.expect_punct(P::RBrace)?;
        Ok(ProofBlock { steps, span: self.sp(lo) })
    }

    fn proof_step(&mut self) -> PResult<ProofStep> {
        let lo = self.span().lo;
        let kind = match self.kind().clone() {
            T::Kw(K::Assert) => ProofStepKind::Assert(self.assert_stmt()?),
            T::Kw(K::Assume) => ProofStepKind::Assume(self.assume_stmt()?),
            T::Kw(K::Let) => {
                self.bump();
                if let Some(m) = self.eat_kw(K::Mut) {
                    self.report(codes::IMMUTABLE_GHOST, m, "proof bindings are immutable");
                }
                let name = self.binding_name()?;
                let ty = match self.eat_punct(P::Colon) {
                    Some(_) => Some(self.ty(TyPos::Binder)?),
                    None => None,
                };
                self.let_eq()?;
                let init = self.stmt_spec_root(false)?;
                self.semi()?;
                ProofStepKind::Let(ProofLet { name, ty, init })
            }
            T::Kw(K::If) => ProofStepKind::If(self.proof_if()?),
            T::Kw(K::Match) => ProofStepKind::Match(self.proof_match()?),
            T::Ident(_) => {
                let callee = self.path()?;
                if !self.is_punct(P::LParen) {
                    return Err(self.unexpected(
                        "`(`: a proof step that starts with a name is a lemma or axiom call",
                    ));
                }
                self.bump();
                let mut args = Vec::new();
                while !self.is_punct(P::RParen) {
                    if self.is_punct(P::And) {
                        let span = self.span();
                        return Err(self.err(
                            codes::MISPLACED_BORROW,
                            span,
                            "lemma arguments are specification values and are never borrowed",
                        ));
                    }
                    args.push(self.stmt_spec_root(false)?);
                    if self.eat_punct(P::Comma).is_none() {
                        break;
                    }
                }
                self.expect_punct(P::RParen)?;
                self.semi()?;
                ProofStepKind::Call(LemmaCall { callee, args })
            }
            T::Kw(K::Ghost) => {
                return Err(self.err(
                    codes::UNEXPECTED_TOKEN,
                    self.span(),
                    "inside a proof block every binding is ghost; write `let`",
                ))
            }
            _ => {
                return Err(self.unexpected(
                    "a proof step (`assert`, `assume`, `let`, a lemma call, `if` or `match`)",
                ))
            }
        };
        Ok(ProofStep { kind, span: self.sp(lo) })
    }

    /// `ProofIf ::= 'if' SpecExpr ProofBlock ( 'else' ( ProofIf | ProofBlock ) )?`.
    fn proof_if(&mut self) -> PResult<ProofIf> {
        let lo = self.expect_kw(K::If)?.lo;
        if self.is_punct(P::LBrace) {
            return Err(self.err(
                codes::BLOCK_CONDITION,
                self.span(),
                "a block used as a condition must be parenthesised",
            ));
        }
        let cond = self.stmt_spec_root(true)?;
        let then_block = self.proof_block()?;
        let else_branch = if self.eat_kw(K::Else).is_some() {
            if self.is_kw(K::If) {
                Some(ProofElse::If(Box::new(self.nested(|p| p.proof_if())?)))
            } else if self.is_punct(P::LBrace) {
                Some(ProofElse::Block(self.proof_block()?))
            } else {
                return Err(self.unexpected("`if` or `{` after `else`"));
            }
        } else {
            None
        };
        Ok(ProofIf { cond, then_block, else_branch, span: self.sp(lo) })
    }

    /// `'match' SpecExpr '{' ( Pattern '=>' ProofBlock ','? )* '}'`.
    fn proof_match(&mut self) -> PResult<ProofMatch> {
        self.expect_kw(K::Match)?;
        if self.is_punct(P::LBrace) {
            return Err(self.err(
                codes::BLOCK_CONDITION,
                self.span(),
                "a block used as a scrutinee must be parenthesised",
            ));
        }
        let scrutinee = self.stmt_spec_root(true)?;
        self.expect_punct(P::LBrace)?;
        let mut arms = Vec::new();
        while !self.is_punct(P::RBrace) {
            let lo = self.span().lo;
            let pattern = self.pattern()?;
            self.expect_punct(P::FatArrow)?;
            if !self.is_punct(P::LBrace) {
                return Err(self.unexpected("`{`: the body of a proof `match` arm is a proof block"));
            }
            let body = self.proof_block()?;
            let span = self.sp(lo);
            let comma = self.eat_punct(P::Comma).is_some();
            arms.push(ProofArm { pattern, body, comma, span });
        }
        self.expect_punct(P::RBrace)?;
        Ok(ProofMatch { scrutinee, arms })
    }

    // =========================================================================================
    // Expressions
    // =========================================================================================

    fn expr(&mut self, ctx: Ctx) -> PResult<Expr> {
        self.nested(|p| p.climb(ctx, 2))
    }

    fn binary(&self, op: BinaryOp, op_span: Span, lhs: Expr, rhs: Expr, lo: u32) -> Expr {
        Expr {
            kind: ExprKind::Binary { op, op_span, lhs: Box::new(lhs), rhs: Box::new(rhs) },
            span: self.sp(lo),
        }
    }

    /// The binary operator (levels 2–12 of ch. 01 §2.1) at the current token, if any. A single
    /// `|` is no operator where it closes a binder list.
    fn peek_binop(&self, ctx: Ctx) -> Option<BinaryOp> {
        let T::Punct(p) = self.kind() else { return None };
        Some(match p {
            P::Iff => BinaryOp::Iff,
            P::Implies => BinaryOp::Implies,
            P::OrOr => BinaryOp::Or,
            P::AndAnd => BinaryOp::And,
            P::EqEq => BinaryOp::Eq,
            P::Ne => BinaryOp::Ne,
            P::Lt => BinaryOp::Lt,
            P::Le => BinaryOp::Le,
            P::Gt => BinaryOp::Gt,
            P::Ge => BinaryOp::Ge,
            P::Or if ctx.no_bar => return None,
            P::Or => BinaryOp::BitOr,
            P::Caret => BinaryOp::BitXor,
            P::And => BinaryOp::BitAnd,
            P::Shl => BinaryOp::Shl,
            P::Shr => BinaryOp::Shr,
            P::ShlWrap => BinaryOp::ShlWrap,
            P::Plus => BinaryOp::Add,
            P::Minus => BinaryOp::Sub,
            P::PlusWrap => BinaryOp::AddWrap,
            P::MinusWrap => BinaryOp::SubWrap,
            P::Star => BinaryOp::Mul,
            P::Slash => BinaryOp::Div,
            P::Percent => BinaryOp::Rem,
            P::StarWrap => BinaryOp::MulWrap,
            _ => return None,
        })
    }

    /// Precedence climbing over the binary levels `min..=12` of ch. 01 §2.1: left-associative
    /// levels loop, `==>` (level 3) recurses to the right, `<==>` (level 2) takes one operator,
    /// and a run of comparisons (level 6) is one chain.
    fn climb(&mut self, ctx: Ctx, min: u8) -> PResult<Expr> {
        let lo = self.span().lo;
        let mut lhs = self.cast(ctx)?;
        let mut length = 0;
        while let Some(op) = self.peek_binop(ctx) {
            let level = op.level();
            if level < min {
                break;
            }
            length += 1;
            if self.depth + length > MAX_NESTING {
                return Err(self.too_deep());
            }
            if op.is_comparison() {
                lhs = self.comparison_chain(ctx, lhs, lo)?;
                continue;
            }
            let op_span = self.bump();
            self.check_binop(ctx, op, op_span)?;
            let rhs = if op == BinaryOp::Implies {
                self.nested(|p| p.climb(ctx, level))?
            } else {
                self.climb(ctx, level + 1)?
            };
            if op == BinaryOp::Iff && self.is_punct(P::Iff) {
                return Err(self.err(
                    codes::IFF_CHAIN,
                    self.span(),
                    "`<==>` is not associative; parenthesise one side",
                ));
            }
            lhs = self.binary(op, op_span, lhs, rhs, lo);
        }
        Ok(lhs)
    }

    fn check_binop(&mut self, ctx: Ctx, op: BinaryOp, op_span: Span) -> PResult<()> {
        if op.is_spec_only() {
            self.spec_only(ctx, op_span, "`<==>` and `==>`");
        }
        let wrapping = matches!(op, BinaryOp::AddWrap | BinaryOp::SubWrap | BinaryOp::MulWrap | BinaryOp::ShlWrap);
        if wrapping && self.is_punct(P::Eq) && self.span().lo == op_span.hi {
            let span = Span::new(self.file, op_span.lo, op_span.hi + 1);
            let msg = format!("`{0}=` does not exist; write `x = x {0} y`", op.as_str());
            return Err(self.err(codes::WRAPPING_COMPOUND_ASSIGN, span, msg));
        }
        Ok(())
    }

    /// Level 6: comparisons. One comparison is a binary node; a run of two or more is one
    /// chain node in specifications and an error in executable expressions.
    fn comparison_chain(&mut self, ctx: Ctx, first: Expr, lo: u32) -> PResult<Expr> {
        let mut links: Vec<ChainLink> = Vec::new();
        while let Some(op) = self.peek_binop(ctx).filter(|op| op.is_comparison()) {
            let op_span = self.bump();
            let operand = self.climb(ctx, 7)?;
            links.push(ChainLink { op, op_span, operand });
        }
        if links.len() == 1 {
            let l = links.pop().expect("one link");
            return Ok(self.binary(l.op, l.op_span, first, l.operand, lo));
        }
        if ctx.mode == Mode::Exec {
            let span = links[1].op_span;
            self.report(
                codes::EXEC_COMPARISON_CHAIN,
                span,
                "more than one comparison operator in an executable expression; comparison chains \
                 exist only in specifications (parenthesise to compare a Boolean result)",
            );
        }
        Ok(Expr { kind: ExprKind::Chain { first: Box::new(first), rest: links }, span: self.sp(lo) })
    }

    /// Level 13: `as T`, `as% T`.
    fn cast(&mut self, ctx: Ctx) -> PResult<Expr> {
        let lo = self.span().lo;
        let mut e = self.unary(ctx)?;
        let mut length = 0;
        loop {
            let kind = match self.kind() {
                T::Kw(K::As) => CastKind::As,
                T::Punct(P::AsWrap) => CastKind::AsWrap,
                _ => break,
            };
            length += 1;
            if self.depth + length > MAX_NESTING {
                return Err(self.too_deep());
            }
            let kw_span = self.bump();
            let ty = self.ty(TyPos::Cast)?;
            e = Expr { kind: ExprKind::Cast { expr: Box::new(e), kind, kw_span, ty }, span: self.sp(lo) };
        }
        Ok(e)
    }

    /// Level 14: unary `-` and `!`.
    fn unary(&mut self, ctx: Ctx) -> PResult<Expr> {
        let lo = self.span().lo;
        let op = match self.kind() {
            T::Punct(P::Minus) => Some(UnaryOp::Neg),
            T::Punct(P::Bang) => Some(UnaryOp::Not),
            _ => None,
        };
        if let Some(op) = op {
            let op_span = self.bump();
            let operand = self.nested(|p| p.unary(ctx))?;
            return Ok(Expr {
                kind: ExprKind::Unary { op, op_span, operand: Box::new(operand) },
                span: self.sp(lo),
            });
        }
        match self.kind() {
            T::Punct(P::And | P::AndAnd) => Err(self.err(
                codes::MISPLACED_BORROW,
                self.span(),
                "a borrow `&…` is only allowed as an argument of an executable call",
            )),
            T::Punct(P::Star) => Err(self.err(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                "there is no dereference operator in 0.1; reference parameters are accessed \
                 transparently",
            )),
            _ => self.postfix(ctx),
        }
    }

    /// Level 15: `Postfix ::= Primary Suffix*`.
    ///
    /// The functions on the recursive path of expressions (`climb`, `cast`, `unary`,
    /// `postfix`, `primary`) are kept small, with the bulky cases in separate functions, so that
    /// a nesting level costs little stack.
    fn postfix(&mut self, ctx: Ctx) -> PResult<Expr> {
        let lo = self.span().lo;
        let mut e = self.primary(ctx)?;
        let mut length = 0;
        loop {
            let dot = self.is_punct(P::Dot);
            if !dot && !self.is_punct(P::LBracket) {
                return Ok(e);
            }
            length += 1;
            if self.depth + length > MAX_NESTING {
                return Err(self.too_deep());
            }
            e = if dot { self.dot_suffix(ctx, e, lo)? } else { self.index_suffix(ctx, e, lo)? };
        }
    }

    /// `Postfix '[' Expr ']'`.
    fn index_suffix(&mut self, ctx: Ctx, base: Expr, lo: u32) -> PResult<Expr> {
        self.expect_punct(P::LBracket)?;
        let index = self.expr(ctx.lifted())?;
        if self.is_punct(P::DotDot) {
            return Err(self.unsupported(Unsupported::ElementBorrows, self.span()));
        }
        self.expect_punct(P::RBracket)?;
        let kind = ExprKind::Index { base: Box::new(base), index: Box::new(index) };
        Ok(Expr { kind, span: self.sp(lo) })
    }

    /// `Postfix '.' Ident` (a field) or `Postfix '.' <built-in> '(' … ')'`.
    fn dot_suffix(&mut self, ctx: Ctx, base: Expr, lo: u32) -> PResult<Expr> {
        self.expect_punct(P::Dot)?;
        let name = match self.kind() {
            T::Ident(name) => name.clone(),
            T::Int(_) => return Err(self.unsupported(Unsupported::Tuples, self.span())),
            _ => return Err(self.unexpected("a field name")),
        };
        let name_span = self.bump();
        let base = Box::new(base);
        if !self.is_punct(P::LParen) {
            let field = Ident { name, span: name_span };
            return Ok(Expr { kind: ExprKind::Field { base, field }, span: self.sp(lo) });
        }
        let arity = match name.as_str() {
            "len" => 0,
            "push" | "concat" => 1,
            "update" | "subrange" => 2,
            _ => return Err(self.unsupported(Unsupported::Methods, name_span)),
        };
        if name != "len" {
            let what = "sequence operations `update`, `subrange`, `push` and `concat`";
            self.spec_only(ctx, name_span, what);
        }
        let mut args = self.builtin_args(ctx, &name, arity, name_span)?.into_iter();
        let mut next = || Box::new(args.next().expect("arity checked"));
        let kind = match name.as_str() {
            "len" => ExprKind::Len(base),
            "push" => ExprKind::SeqPush { base, value: next() },
            "concat" => ExprKind::SeqConcat { base, other: next() },
            "update" => {
                let index = next();
                let value = next();
                ExprKind::SeqUpdate { base, index, value }
            }
            _ => {
                let lo_e = next();
                let hi = next();
                ExprKind::SeqSubrange { base, lo: lo_e, hi }
            }
        };
        Ok(Expr { kind, span: self.sp(lo) })
    }

    /// A built-in operation's argument list has exactly `arity` arguments and no trailing comma.
    fn builtin_args(&mut self, ctx: Ctx, name: &str, arity: usize, name_span: Span) -> PResult<Vec<Expr>> {
        let open = self.expect_punct(P::LParen)?;
        let mut args = Vec::new();
        if !self.is_punct(P::RParen) {
            loop {
                args.push(self.expr(ctx.lifted())?);
                if self.eat_punct(P::Comma).is_none() {
                    break;
                }
            }
        }
        let close = self.expect_punct(P::RParen)?;
        if args.len() != arity {
            let plural = if arity == 1 { "" } else { "s" };
            return Err(self.err(
                codes::BUILTIN_ARITY,
                name_span.to(open).to(close),
                format!("`{name}` takes {arity} argument{plural}, found {}", args.len()),
            ));
        }
        Ok(args)
    }

    fn primary(&mut self, ctx: Ctx) -> PResult<Expr> {
        let lo = self.span().lo;
        let kind = match self.kind() {
            T::Ident(_) => return self.path_expr(ctx),
            T::Punct(P::LParen) => self.paren_expr(ctx)?,
            T::Punct(P::LBracket) => self.array_expr(ctx)?,
            T::Punct(P::LBrace) => ExprKind::Block(self.block_of(ctx.mode)?),
            T::Kw(K::If) => ExprKind::If(self.if_expr(ctx)?),
            T::Kw(K::Match) => ExprKind::Match(self.match_expr(ctx)?),
            T::Kw(K::Forall | K::Exists) => ExprKind::Quant(self.quantifier(ctx)?),
            T::Kw(K::SomeCtor) => self.some_expr(ctx)?,
            T::Kw(K::Old) => self.old_expr(ctx)?,
            _ => self.atom(ctx)?,
        };
        Ok(Expr { kind, span: self.sp(lo) })
    }

    /// `'(' ')'` or `'(' Expr ')'`.
    fn paren_expr(&mut self, ctx: Ctx) -> PResult<ExprKind> {
        self.expect_punct(P::LParen)?;
        if self.eat_punct(P::RParen).is_some() {
            return Ok(ExprKind::Unit);
        }
        let inner = self.expr(ctx.lifted())?;
        if self.is_punct(P::Comma) {
            return Err(self.unsupported(Unsupported::Tuples, self.span()));
        }
        self.expect_punct(P::RParen)?;
        Ok(ExprKind::Paren(Box::new(inner)))
    }

    /// `'[' ( Expr ( ',' Expr )* ','? )? ']'` or `'[' Expr ';' Expr ']'`.
    fn array_expr(&mut self, ctx: Ctx) -> PResult<ExprKind> {
        self.expect_punct(P::LBracket)?;
        if self.eat_punct(P::RBracket).is_some() {
            return Ok(ExprKind::Array(Vec::new()));
        }
        let first = self.expr(ctx.lifted())?;
        if self.eat_punct(P::Semi).is_some() {
            let len = self.expr(ctx.lifted())?;
            self.expect_punct(P::RBracket)?;
            return Ok(ExprKind::Repeat { elem: Box::new(first), len: Box::new(len) });
        }
        let mut elems = vec![first];
        while self.eat_punct(P::Comma).is_some() {
            if self.is_punct(P::RBracket) {
                break;
            }
            elems.push(self.expr(ctx.lifted())?);
        }
        self.expect_punct(P::RBracket)?;
        Ok(ExprKind::Array(elems))
    }

    /// `'Some' '(' Expr ')'`.
    fn some_expr(&mut self, ctx: Ctx) -> PResult<ExprKind> {
        self.expect_kw(K::SomeCtor)?;
        self.expect_punct(P::LParen)?;
        let inner = self.expr(ctx.lifted())?;
        self.expect_punct(P::RParen)?;
        Ok(ExprKind::OptionSome(Box::new(inner)))
    }

    /// ✦ `'old' '(' SpecExpr ')'`.
    fn old_expr(&mut self, ctx: Ctx) -> PResult<ExprKind> {
        let kw = self.expect_kw(K::Old)?;
        self.spec_only(ctx, kw, "`old` and `result`");
        self.expect_punct(P::LParen)?;
        let saved = self.in_old;
        self.in_old = true;
        let inner = self.expr(Ctx::new(Mode::Spec));
        self.in_old = saved;
        let inner = inner?;
        self.expect_punct(P::RParen)?;
        Ok(ExprKind::Old(Box::new(inner)))
    }

    /// The primaries that do not contain expressions, and the errors for tokens that cannot
    /// start an expression.
    fn atom(&mut self, ctx: Ctx) -> PResult<ExprKind> {
        let lo = self.span().lo;
        let tok = self.toks[self.pos].clone();
        let kind = match tok.kind {
            T::Int(it) => {
                self.bump();
                ExprKind::Int(IntLit {
                    value: it.value,
                    radix: it.radix,
                    suffix: it.suffix,
                    text: self.text(tok.span),
                })
            }
            T::Kw(K::True) => {
                self.bump();
                ExprKind::Bool(true)
            }
            T::Kw(K::False) => {
                self.bump();
                ExprKind::Bool(false)
            }
            T::ByteString(s) => {
                self.bump();
                ExprKind::ByteString(StrLit { bytes: s.bytes, text: self.text(tok.span) })
            }
            T::Str(s) => {
                // Accepted only as the whole argument of `print_str` (see `arg`).
                self.report_unsupported(Unsupported::StringValues, tok.span);
                self.bump();
                ExprKind::Str(StrLit { bytes: s.bytes, text: self.text(tok.span) })
            }
            T::Kw(K::NoneCtor) => {
                self.bump();
                ExprKind::OptionNone
            }
            T::Kw(k) if k.int_type().is_some() => {
                let ty = k.int_type().expect("checked");
                self.bump();
                if self.eat_punct(P::ColonColon).is_none() {
                    return Err(self.unexpected(&format!(
                        "`::MIN` or `::MAX` after `{}` (a type is not an expression)",
                        k.as_str()
                    )));
                }
                let bound = match self.kind() {
                    T::Ident(n) if n == "MIN" => IntBound::Min,
                    T::Ident(n) if n == "MAX" => IntBound::Max,
                    _ => return Err(self.unexpected("`MIN` or `MAX`")),
                };
                self.bump();
                ExprKind::IntBound { ty, bound }
            }
            T::Kw(K::SeqTy) => {
                self.bump();
                self.expect_punct(P::ColonColon)?;
                let name_span = self.span();
                if !matches!(self.kind(), T::Ident(n) if n == "empty") {
                    return Err(self.unexpected("`empty` (the only associated operation of `Seq`)"));
                }
                self.bump();
                self.spec_only(ctx, self.sp(lo), "`Seq::empty()` and other sequence operations");
                self.builtin_args(ctx, "Seq::empty", 0, name_span)?;
                ExprKind::SeqEmpty
            }
            T::Kw(k @ (K::OptionTy | K::Bool | K::Int | K::Nat)) => {
                return Err(self.err(
                    codes::UNEXPECTED_TOKEN,
                    tok.span,
                    format!(
                        "expected an expression, found the type `{}`; write `Some(…)` or `None` \
                         for options",
                        k.as_str()
                    ),
                ))
            }
            T::Kw(K::Unreachable) => {
                if ctx.mode == Mode::Spec {
                    self.report(
                        codes::EXEC_ONLY_IN_SPEC,
                        tok.span,
                        "`unreachable` does not exist in specifications",
                    );
                }
                self.bump();
                ExprKind::Unreachable
            }
            T::Kw(K::Result) => {
                if ctx.mode == Mode::Exec {
                    self.spec_only(ctx, tok.span, "`old` and `result`");
                } else if !self.allow_result {
                    self.report(
                        codes::MISPLACED_RESULT,
                        tok.span,
                        "`result` exists only in `ensures` clauses of exec functions",
                    );
                } else if self.in_old {
                    self.report(codes::MISPLACED_RESULT, tok.span, "`result` cannot occur inside `old(…)`");
                }
                self.bump();
                ExprKind::Result
            }
            T::Kw(K::SelfValue) => {
                if !self.allow_self {
                    self.report(
                        codes::MISPLACED_SELF,
                        tok.span,
                        "`self` exists only in the `where` predicate of a refinement type",
                    );
                }
                self.bump();
                if self.is_punct(P::Dot) && matches!(self.kind_at(1), T::Ident(_)) && self.is_punct_at(2, P::LParen) {
                    let span = self.toks[self.pos + 1].span;
                    if !matches!(self.kind_at(1), T::Ident(n) if n == "len") {
                        return Err(self.unsupported(Unsupported::Methods, span));
                    }
                }
                ExprKind::SelfValue
            }
            T::Punct(P::Or | P::OrOr) => return Err(self.unsupported(Unsupported::Closures, tok.span)),
            T::Kw(K::Return) => {
                return Err(self.err(
                    codes::UNEXPECTED_TOKEN,
                    tok.span,
                    "`return` is a statement, not an expression",
                ))
            }
            T::Kw(K::While) => {
                return Err(self.err(
                    codes::UNEXPECTED_TOKEN,
                    tok.span,
                    "`while` is a statement, not an expression",
                ))
            }
            T::Kw(K::Loop) => return Err(self.unsupported(Unsupported::LoopLoops, tok.span)),
            T::Kw(K::For) => return Err(self.unsupported(Unsupported::ForLoops, tok.span)),
            T::Kw(K::Break) => return Err(self.unsupported(Unsupported::Break, tok.span)),
            T::Kw(K::Continue) => return Err(self.unsupported(Unsupported::Continue, tok.span)),
            T::Kw(K::Underscore) => {
                return Err(self.err(codes::UNEXPECTED_TOKEN, tok.span, "`_` is not an expression"))
            }
            _ => return Err(self.unexpected("an expression")),
        };
        Ok(kind)
    }

    /// A primary that starts with a name: path, call or struct literal.
    fn path_expr(&mut self, ctx: Ctx) -> PResult<Expr> {
        let lo = self.span().lo;
        if self.is_punct_at(1, P::Bang)
            && matches!(self.kind_at(2), T::Punct(P::LParen | P::LBracket | P::LBrace))
        {
            return Err(self.unsupported(Unsupported::Macros, self.span()));
        }
        if self.is_punct_at(1, P::ColonColon) && self.is_punct_at(2, P::Lt) {
            return Err(self.unsupported(Unsupported::Generics, self.toks[self.pos + 2].span));
        }
        let path = self.path()?;
        if self.is_punct(P::ColonColon) && self.is_punct_at(1, P::Lt) {
            return Err(self.unsupported(Unsupported::Generics, self.toks[self.pos + 1].span));
        }
        let kind = if self.is_punct(P::LParen) {
            let args = self.call_args(ctx, &path)?;
            ExprKind::Call(Call { callee: path, args })
        } else if self.is_punct(P::LBrace) && !ctx.no_struct {
            ExprKind::StructLit(self.struct_lit(ctx, path)?)
        } else {
            ExprKind::Path(path)
        };
        Ok(Expr { kind, span: self.sp(lo) })
    }

    /// `'(' ( Arg ( ',' Arg )* ','? )? ')'`.
    fn call_args(&mut self, ctx: Ctx, callee: &Path) -> PResult<Vec<Arg>> {
        self.expect_punct(P::LParen)?;
        let mode = if ctx.mode == Mode::Spec { Mode::Spec } else { Mode::Neutral };
        let is_print_str = callee.prefix.is_none() && callee.name.name == "print_str";
        let mut args = Vec::new();
        while !self.is_punct(P::RParen) {
            args.push(self.arg(mode, is_print_str)?);
            if self.eat_punct(P::Comma).is_none() {
                break;
            }
        }
        self.expect_punct(P::RParen)?;
        Ok(args)
    }

    /// `Arg ::= Expr | '&' 'mut'? Expr`.
    fn arg(&mut self, mode: Mode, is_print_str: bool) -> PResult<Arg> {
        let lo = self.span().lo;
        if is_print_str {
            if let T::Str(s) = self.kind().clone() {
                if matches!(self.kind_at(1), T::Punct(P::Comma | P::RParen)) {
                    let span = self.bump();
                    let lit = StrLit { bytes: s.bytes, text: self.text(span) };
                    let expr = Expr { kind: ExprKind::Str(lit), span };
                    return Ok(Arg { borrow: None, expr, span });
                }
            }
        }
        let borrow = if self.is_punct(P::And) {
            let amp = self.bump();
            if mode == Mode::Spec {
                self.report(
                    codes::MISPLACED_BORROW,
                    amp,
                    "borrows do not exist in specifications; pass the value",
                );
            }
            Some(if self.eat_kw(K::Mut).is_some() { BorrowKind::Mut } else { BorrowKind::Shared })
        } else if self.is_punct(P::AndAnd) {
            return Err(self.unsupported(Unsupported::StoredReferences, self.span()));
        } else {
            None
        };
        let expr = self.expr(Ctx::new(mode))?;
        if borrow.is_some() {
            self.check_borrow_place(&expr);
        }
        Ok(Arg { borrow, expr, span: self.sp(lo) })
    }

    /// `Path '{' ( Ident ':' Expr ( ',' Ident ':' Expr )* ','? )? '}'`.
    fn struct_lit(&mut self, ctx: Ctx, path: Path) -> PResult<StructLit> {
        self.expect_punct(P::LBrace)?;
        let mut fields = Vec::new();
        while !self.is_punct(P::RBrace) {
            if self.is_punct(P::DotDot) {
                return Err(self.err(
                    codes::UNEXPECTED_TOKEN,
                    self.span(),
                    "struct update syntax `..base` is not part of 0.1; list every field",
                ));
            }
            let lo = self.span().lo;
            let name = self.ident("a field name")?;
            if !self.is_punct(P::Colon) {
                return Err(self.unexpected("`:`; struct literal fields are written `name: value`"));
            }
            self.bump();
            let value = self.expr(ctx.lifted())?;
            fields.push(FieldInit { name, value, span: self.sp(lo) });
            if self.eat_punct(P::Comma).is_none() {
                break;
            }
        }
        self.expect_punct(P::RBrace)?;
        Ok(StructLit { path, fields })
    }

    /// `If ::= 'if' Cond Block ( 'else' ( If | Block ) )?`.
    fn if_expr(&mut self, ctx: Ctx) -> PResult<IfExpr> {
        let lo = self.expect_kw(K::If)?.lo;
        let cond = self.cond(ctx.mode)?;
        let then_block = self.block_of(ctx.mode)?;
        let else_branch = if self.eat_kw(K::Else).is_some() {
            if self.is_kw(K::If) {
                Some(Else::If(Box::new(self.nested(|p| p.if_expr(ctx))?)))
            } else if self.is_punct(P::LBrace) {
                Some(Else::Block(self.block_of(ctx.mode)?))
            } else {
                return Err(self.unexpected("`if` or `{` after `else`"));
            }
        } else {
            None
        };
        Ok(IfExpr { cond: Box::new(cond), then_block, else_branch, span: self.sp(lo) })
    }

    /// `Match ::= 'match' Cond '{' Arm* '}'`, `Arm ::= Pattern '=>' Expr ','?`.
    fn match_expr(&mut self, ctx: Ctx) -> PResult<MatchExpr> {
        self.expect_kw(K::Match)?;
        let scrutinee = self.cond(ctx.mode)?;
        self.expect_punct(P::LBrace)?;
        let mut arms = Vec::new();
        while !self.is_punct(P::RBrace) {
            let lo = self.span().lo;
            let pattern = self.pattern()?;
            self.expect_punct(P::FatArrow)?;
            let (body, is_block) = if self.is_punct(P::LBrace) {
                let blo = self.span().lo;
                let b = self.block_of(ctx.mode)?;
                (Expr { kind: ExprKind::Block(b), span: self.sp(blo) }, true)
            } else if self.is_kw(K::Return) {
                return Err(self.err(
                    codes::ARM_NEEDS_BLOCK,
                    self.span(),
                    "a `return` arm body needs a block: `=> { return …; }`",
                ));
            } else {
                let e = self.expr(Ctx::new(ctx.mode))?;
                if self.at_assign_op() {
                    return Err(self.err(
                        codes::ARM_NEEDS_BLOCK,
                        self.span(),
                        "an assignment arm body needs a block: `=> { x = e; }`",
                    ));
                }
                (e, false)
            };
            let span = self.sp(lo);
            let comma = self.eat_punct(P::Comma).is_some();
            if !comma && !is_block && !self.is_punct(P::RBrace) {
                let at = Span::new(self.file, span.hi, span.hi);
                self.report(
                    codes::MISSING_ARM_COMMA,
                    at,
                    "expected `,` after a match arm whose body is not a block",
                );
            }
            arms.push(Arm { pattern, body, comma, span });
        }
        self.expect_punct(P::RBrace)?;
        Ok(MatchExpr { scrutinee: Box::new(scrutinee), arms })
    }

    /// `Pattern`.
    fn pattern(&mut self) -> PResult<Pattern> {
        let lo = self.span().lo;
        let tok = self.toks[self.pos].clone();
        let int_lit = |p: &Self, it: lexer::IntToken, span: Span| IntLit {
            value: it.value,
            radix: it.radix,
            suffix: it.suffix,
            text: p.text(span),
        };
        let kind = match tok.kind {
            T::Kw(K::Underscore) => {
                self.bump();
                PatternKind::Wildcard
            }
            T::Kw(K::SomeCtor) => {
                self.bump();
                self.expect_punct(P::LParen)?;
                let binding = match self.kind().clone() {
                    T::Ident(name) => SomeBinding::Name(Ident { name, span: self.bump() }),
                    T::Kw(K::Underscore) => SomeBinding::Wildcard(self.bump()),
                    _ => {
                        return Err(self.err(
                            codes::BAD_PATTERN,
                            self.span(),
                            "a `Some` pattern binds a name or `_` in 0.1",
                        ))
                    }
                };
                self.expect_punct(P::RParen)?;
                PatternKind::OptionSome(binding)
            }
            T::Kw(K::NoneCtor) => {
                self.bump();
                PatternKind::OptionNone
            }
            T::Kw(K::True) => {
                self.bump();
                PatternKind::Bool(true)
            }
            T::Kw(K::False) => {
                self.bump();
                PatternKind::Bool(false)
            }
            T::Punct(P::Minus) => {
                self.bump();
                let t = self.toks[self.pos].clone();
                let T::Int(it) = t.kind else {
                    return Err(self.unexpected("an integer literal after `-` in a pattern"));
                };
                self.bump();
                PatternKind::Int { negative: true, lit: int_lit(self, it, t.span) }
            }
            T::Int(it) => {
                self.bump();
                PatternKind::Int { negative: false, lit: int_lit(self, it, tok.span) }
            }
            T::Ident(_) => {
                let path = self.path()?;
                match path.prefix {
                    Some(enum_name) => PatternKind::Variant { enum_name, variant: path.name },
                    None => {
                        return Err(self.err(
                            codes::BAD_PATTERN,
                            path.span,
                            "a bare name is not a pattern in 0.1; use `_`, `Some(name)` or \
                             `Enum::Variant`",
                        ))
                    }
                }
            }
            T::Punct(P::LParen) => return Err(self.unsupported(Unsupported::Tuples, tok.span)),
            _ => return Err(self.unexpected("a pattern")),
        };
        if self.is_punct(P::Or) {
            return Err(self.err(
                codes::BAD_PATTERN,
                self.span(),
                "or-patterns are not part of 0.1; write one arm per pattern",
            ));
        }
        if self.is_punct(P::DotDot) {
            return Err(self.err(codes::BAD_PATTERN, self.span(), "range patterns are not part of 0.1"));
        }
        Ok(Pattern { kind, span: self.sp(lo) })
    }

    /// `forall |Binders| e`, `exists |Binders| e`.
    fn quantifier(&mut self, ctx: Ctx) -> PResult<Quant> {
        let kw_span = self.span();
        let kind = if self.is_kw(K::Forall) { QuantKind::Forall } else { QuantKind::Exists };
        self.bump();
        self.spec_only(ctx, kw_span, "quantifiers");
        if self.is_punct(P::OrOr) {
            return Err(self.err(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                "a quantifier needs at least one binder: `forall |x: T| …`",
            ));
        }
        self.expect_punct(P::Or)?;
        let mut binders: Vec<Binder> = Vec::new();
        loop {
            let lo = self.span().lo;
            let name = self.ident("a binder name")?;
            let kind = if self.eat_punct(P::Colon).is_some() {
                BinderKind::Typed(self.ty(TyPos::Binder)?)
            } else if self.eat_kw(K::In).is_some() {
                // The lower endpoint extends to the first `..` at the same depth; the upper to
                // the first `,` or single `|` at the same depth (ch. 01 §2.1).
                let lo_e = self.expr(Ctx { mode: Mode::Spec, no_struct: ctx.no_struct, no_bar: false })?;
                self.expect_punct(P::DotDot)?;
                let hi_e = self.expr(Ctx { mode: Mode::Spec, no_struct: ctx.no_struct, no_bar: true })?;
                BinderKind::Range { lo: Box::new(lo_e), hi: Box::new(hi_e) }
            } else {
                return Err(self.unexpected("`:` or `in` after the binder name"));
            };
            if binders.iter().any(|b| b.name.name == name.name) {
                let msg = format!("`{}` is bound twice in one binder list", name.name);
                self.report(codes::DUPLICATE_BINDER, name.span, msg);
            }
            binders.push(Binder { name, kind, span: self.sp(lo) });
            if self.eat_punct(P::Comma).is_some() {
                continue;
            }
            self.expect_punct(P::Or)?;
            break;
        }
        let body = self.expr(Ctx { mode: Mode::Spec, no_struct: ctx.no_struct, no_bar: ctx.no_bar })?;
        Ok(Quant { kind, binders, body: Box::new(body) })
    }
}

#[cfg(test)]
mod tests;
