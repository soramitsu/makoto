//! Recursive-descent parser with precedence climbing (`kotowari/01-language.md` §2).
//!
//! Error handling: a diagnostic that leaves the parser unable to continue the current
//! construct returns [`Fatal`], which unwinds to the nearest statement (or proof step) or
//! item, where the parser skips to a synchronisation point and continues. Diagnostics that do
//! not disturb the parse (a clause on the wrong item, `result` in the wrong place, a
//! construct outside the profile that has an obvious extent, …) are reported and parsing goes
//! on, so that one file yields every independent error.
//!
//! The parser accepts the grammar of the 0.2 services profile (ch. 01 §8). It refuses what
//! 0.2 still excludes (ch. 09 §1) with the codes of [`Unsupported`] and the message of
//! [`crate::profile::refusal`].

use crate::ast::*;
use crate::codes::{self, Unsupported};
use crate::lexer::{self, Comment, CommentKind, Kw as K, Punct as P, Token, TokenKind as T};
use makoto_base::{Diagnostics, Digest, FileId, Span};
use std::collections::BTreeSet;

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
        receiver: false,
        subslice_depth: None,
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
    // Without split type closers, the lexer's token buffer is already in parser order.
    if p.splits.is_empty() {
        return Parsed { file: ast, tokens: p.toks, comments: p.comments, diags };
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
    /// [0.2] The outermost type of a closure parameter, a function type parameter or a `Fn`
    /// bound parameter: a reference type is legal (ch. 01 §8.8).
    FnParam,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ClauseOwner {
    Fn,
    SpecFn,
    Lemma,
    Axiom,
    Loop,
    /// [0.2] A contracted function type (ch. 02 §11.6): `requires`, `ensures`, `uses`.
    FnType,
    /// [0.2] A closure with a written contract: `requires`, `ensures`, `uses` (it cannot
    /// recurse, so it has no `decreases`).
    Closure,
}

impl ClauseOwner {
    fn allows(self, k: K) -> bool {
        match self {
            ClauseOwner::Fn => matches!(k, K::Requires | K::Ensures | K::Decreases | K::Uses),
            ClauseOwner::SpecFn => matches!(k, K::Requires | K::Decreases),
            ClauseOwner::Lemma => matches!(k, K::Requires | K::Ensures | K::Decreases),
            ClauseOwner::Axiom => matches!(k, K::Requires | K::Ensures),
            ClauseOwner::Loop => matches!(k, K::Invariant | K::Decreases),
            ClauseOwner::FnType | ClauseOwner::Closure => matches!(k, K::Requires | K::Ensures | K::Uses),
        }
    }

    fn describe(self) -> &'static str {
        match self {
            ClauseOwner::Fn => "an exec function",
            ClauseOwner::SpecFn => "a spec fn",
            ClauseOwner::Lemma => "a lemma",
            ClauseOwner::Axiom => "an axiom",
            ClauseOwner::Loop => "a loop",
            ClauseOwner::FnType => "a function type",
            ClauseOwner::Closure => "a closure",
        }
    }

    /// `result` is legal in the `ensures` clauses of this owner.
    fn has_result(self) -> bool {
        matches!(self, ClauseOwner::Fn | ClauseOwner::FnType | ClauseOwner::Closure)
    }
}

/// Where a pattern is written: at the top of a match arm (or of `if let`/`while let`), at the
/// top of a `let`, or inside another pattern. A bare name is a binding except at the top of
/// an arm (ch. 01 §8.2 `SubPat`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PatPos {
    Arm,
    Let,
    Sub,
}

enum StmtOrTail {
    Stmt(Stmt),
    Tail(Expr),
}

/// The effects of ch. 01 §5.1 and §8.11.
const EFFECTS: &[&str] = &["io", "alloc", "fs", "net", "time", "rand", "env", "thread"];
/// The effects that 0.2 still excludes (ch. 09 §1).
const FUTURE_EFFECTS: &[&str] = &["ffi", "hw"];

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
    /// [0.2] Inside a function, spec function or lemma that declares a receiver: `self` is
    /// legal in its clauses and body (it survives specification roots and proof blocks).
    receiver: bool,
    /// [0.2] The nesting depth at which an index suffix is the final projection of a borrowed
    /// place, so that a subslice `e[lo..hi]` is legal there (see `index_suffix`).
    subslice_depth: Option<usize>,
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

    fn spelling(&self, span: Span) -> &'s str {
        &self.src[span.lo as usize..span.hi as usize]
    }

    fn text(&self, span: Span) -> String {
        self.spelling(span).to_string()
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
            T::Label(n) => format!("label `'{n}`"),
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
        self.diags.error(u.code(), span, crate::profile::refusal(u));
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

    /// The current token can close a type argument list (`>`, or a `>>`, `>=`, `>>=` to split).
    fn is_type_close(&self) -> bool {
        matches!(self.kind(), T::Punct(P::Gt | P::Shr | P::Ge | P::ShrAssign))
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
            T::Kw(K::Fn) => ItemKind::Fn(self.fn_item(None)?),
            T::Kw(K::Partial) => {
                let partial = self.bump();
                if !self.is_kw(K::Fn) {
                    return Err(self.unexpected("`fn` after `partial`"));
                }
                ItemKind::Fn(self.fn_item(Some(partial))?)
            }
            T::Kw(K::Spec) => ItemKind::SpecFn(self.spec_fn_item()?),
            T::Kw(K::Lemma) => ItemKind::Lemma(self.lemma_item(false)?),
            T::Kw(K::Axiom) => ItemKind::Axiom(self.axiom_item()?),
            T::Kw(K::Trait) => ItemKind::Trait(self.trait_item()?),
            T::Kw(K::Impl) => ItemKind::Impl(self.impl_item()?),
            T::Kw(K::Struct) => ItemKind::Struct(self.struct_item()?),
            T::Kw(K::Enum) => ItemKind::Enum(self.enum_item()?),
            T::Kw(K::Type) => ItemKind::TypeAlias(self.type_alias_item()?),
            T::Kw(K::Const) if self.is_kw_at(1, K::Fn) => {
                let token = self.bump();
                let mut f = self.fn_item(None)?;
                if !attrs.is_empty() || f.body.is_none() || !f.clauses.is_empty() || f.self_param.is_some()
                    || f.generics.is_some() || f.params.iter().any(|p| p.ghost.is_some())
                {
                    self.report(codes::MODIFIER_NOT_ALLOWED, token,
                        "a const fn needs a body and plain parameters without attributes, generics, effects or contracts");
                }
                f.constant = Some(token);
                ItemKind::Fn(f)
            }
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
            T::Kw(K::Extern) => {
                let span = self.span();
                self.report_unsupported(Unsupported::ExternFn, span);
                self.skip_item_body();
                return Ok(None);
            }
            T::Kw(K::Trusted) => return Err(self.unsupported(Unsupported::TrustedFn, self.span())),
            T::Ident(n) if n == "async" && self.is_kw_at(1, K::Fn) => {
                let span = self.span();
                self.report_unsupported(Unsupported::AsyncAwait, span);
                self.skip_item_body();
                return Ok(None);
            }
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
        let item = Item { doc: doc_comment(docs), attrs, vis, kind, span };
        self.check_attrs(&item, false);
        self.check_role(&item);
        Ok(Some(item))
    }

    /// Contract attributes take string literals. All other arguments are identifiers.
    fn attr(&mut self) -> PResult<Attr> {
        let lo = self.expect_punct(P::Hash)?.lo;
        self.expect_punct(P::LBracket)?;
        let name = self.ident("an attribute name")?;
        let mut args = Vec::new();
        let mut cases = Vec::new();
        if self.eat_punct(P::LParen).is_some() {
            loop {
                if matches!(name.name.as_str(), "contract_cases" | "contract_model") {
                    let T::Str(lit) = self.kind().clone() else {
                        return Err(self.unexpected(if name.name == "contract_model" {
                            "a quoted model digest"
                        } else {
                            "a quoted contract case"
                        }));
                    };
                    let span = self.bump();
                    cases.push(StrLit { bytes: lit.bytes, text: self.text(span) });
                } else {
                    args.push(self.ident("an identifier")?);
                }
                if self.eat_punct(P::Comma).is_none() {
                    break;
                }
            }
            self.expect_punct(P::RParen)?;
        }
        self.expect_punct(P::RBracket)?;
        Ok(Attr { name, args, cases, span: self.sp(lo) })
    }

    /// Check each supported attribute's arguments, item kind and uniqueness (ch. 01 §7, §8.3,
    /// §8.5, §8.9): `#[test]`, `#[inline(always)]`, `#[derive(…)]` of `Copy`, `Clone` and `Eq`
    /// on a struct or enum, `#[linear]` on a struct, and `#[err_only_on_alloc_failure]`
    /// on a free function declaration. A total non-generic free function can also
    /// carry `#[contract_cases(...)]` or `#[contract_model(...)]`. [0.2]
    /// `#[clear_registers]` marks an exec function definition whose return clears the
    /// caller-saved registers (D-212); it excludes `#[inline(always)]`. Other derives are
    /// macros, which 0.2 excludes.
    fn check_attrs(&mut self, item: &Item, member: bool) {
        if matches!(item.kind, ItemKind::Example(_) | ItemKind::Use(_) | ItemKind::Mod(_)) {
            return; // already reported
        }
        let data = matches!(item.kind, ItemKind::Struct(_) | ItemKind::Enum(_));
        let inline = item.attrs.iter().any(|a| a.name.name == "inline");
        let mut seen = BTreeSet::new();
        let mut derived = BTreeSet::new();
        for a in &item.attrs {
            let duplicate = !seen.insert(a.name.name.as_str());
            let msg = match a.name.name.as_str() {
                "err_only_on_alloc_failure" => {
                    if !a.args.is_empty() {
                        Some("`#[err_only_on_alloc_failure]` takes no arguments".into())
                    } else if member || !matches!(&item.kind, ItemKind::Fn(f)
                        if f.body.is_none() && f.generics.is_none() && f.partial.is_none())
                    {
                        Some("`#[err_only_on_alloc_failure]` requires a non-generic, total free function declaration in a specification".into())
                    } else {
                        None
                    }
                }
                "contract_cases" | "contract_model" if seen.contains("contract_cases") && seen.contains("contract_model") =>
                    Some("a function cannot declare both contract cases and a contract model".into()),
                "contract_cases" if a.cases.is_empty() || member
                    || !matches!(&item.kind, ItemKind::Fn(f) if f.generics.is_none() && f.partial.is_none()) =>
                    Some("contract cases require a non-generic total free function and quoted equations".into()),
                "contract_cases" if a.cases.iter().any(|s| s.bytes.starts_with(b"model:")) =>
                    Some("the `model:` prefix is reserved for `#[contract_model(...)]`".into()),
                "contract_cases" => None,
                "contract_model" if member
                    || !matches!(&item.kind, ItemKind::Fn(f) if f.generics.is_none() && f.partial.is_none()) =>
                    Some("a contract model requires a non-generic total free function".into()),
                "contract_model" if !matches!(a.cases.as_slice(), [pin]
                    if std::str::from_utf8(&pin.bytes).is_ok_and(|s| s.parse::<Digest>().is_ok())) =>
                    Some("a contract model requires one quoted `sha256:` digest with 64 lowercase hex digits".into()),
                "contract_model" => None,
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
                "derive" if a.args.is_empty() => Some("expected `#[derive(Copy)]`, `#[derive(Clone)]` or `#[derive(Eq)]`".to_string()),
                "derive" => {
                    // Unsupported arguments take precedence, but every recognized
                    // name here still counts for subsequent derive attributes.
                    let mut unsupported = None;
                    let mut repeated = None;
                    for x in &a.args {
                        if !matches!(x.name.as_str(), "Copy" | "Clone" | "Eq") {
                            unsupported.get_or_insert(x.span);
                        } else if !derived.insert(x.name.as_str()) {
                            repeated.get_or_insert(x.name.as_str());
                        }
                    }
                    if let Some(span) = unsupported {
                        self.report_unsupported(Unsupported::Macros, span);
                        None
                    } else if let Some(name) = repeated {
                        Some(format!("`{name}` is derived twice"))
                    } else if !data {
                        Some("`#[derive(…)]` applies only to structs and enums".to_string())
                    } else {
                        None
                    }
                }
                "clear_registers" if !a.args.is_empty() => Some("`#[clear_registers]` takes no arguments".to_string()),
                "clear_registers" if !matches!(&item.kind, ItemKind::Fn(f) if f.body.is_some()) => {
                    Some("`#[clear_registers]` applies only to exec function definitions".to_string())
                }
                "clear_registers" if inline => {
                    Some("`#[clear_registers]` and `#[inline(always)]` exclude each other: an inlined body has no return of its own".to_string())
                }
                "linear" if !a.args.is_empty() => Some("`#[linear]` takes no arguments".to_string()),
                "linear" if !matches!(item.kind, ItemKind::Struct(_)) => {
                    Some("`#[linear]` applies only to structs".to_string())
                }
                "test" | "inline" | "linear" | "clear_registers" => None,
                other => Some(format!(
                    "unknown attribute `{other}`; expected `#[derive(…)]`, `#[linear]`, `#[err_only_on_alloc_failure]`, \
                     `#[contract_cases(…)]`, `#[contract_model(…)]`, `#[test]`, `#[inline(always)]` or `#[clear_registers]`"
                )),
            };
            let msg = msg.or_else(|| {
                (a.name.name != "derive" && duplicate)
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
            // Executable methods follow the free-function declaration/body split.
            // An inherent view has a logical body even in the interface (§8.5).
            (ItemKind::Impl(i), FileRole::Spec | FileRole::Impl)
                if i.trait_ref.is_none() && (role == FileRole::Impl || !i.items.is_empty()) =>
            {
                for member in &i.items {
                    match &member.kind {
                        ItemKind::SpecFn(f) if f.name.name != "view" || f.body.is_none() => self.report(
                            codes::ITEM_NOT_ALLOWED_IN_ROLE,
                            f.name.span,
                            "an inherent specification function must define `spec fn view(&self) -> V` with a body",
                        ),
                        _ => self.check_role(member),
                    }
                }
            }
            (ItemKind::Fn(f), FileRole::Impl) if f.body.is_none() => self.report(
                codes::FN_BODY_ROLE,
                head,
                "a function without a body is a contract declaration, which belongs in the \
                 module's .spec.mkt file",
            ),
            (ItemKind::Fn(f), FileRole::Spec) if f.body.is_some() && f.constant.is_none() => self.report(
                codes::FN_BODY_ROLE,
                head,
                "a .spec.mkt file declares contracts only; the function body belongs in the \
                 module's .mkt file",
            ),
            (ItemKind::SpecFn(f), FileRole::Impl | FileRole::Proof) if f.body.is_none() => self.report(
                codes::FN_BODY_ROLE,
                head,
                "a spec fn without a body is an uninterpreted declaration, which belongs in a \
                 .spec.mkt file",
            ),
            (
                ItemKind::Fn(_)
                | ItemKind::SpecFn(_)
                | ItemKind::TypeAlias(_)
                | ItemKind::Struct(_)
                | ItemKind::Enum(_)
                | ItemKind::Const(_)
                | ItemKind::Use(_)
                | ItemKind::Example(_)
                | ItemKind::Trait(_),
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

    /// `Trait ::= 'trait' Ident Generics? ( ':' Bound ( '+' Bound )* )? '{' TraitItem* '}'`.
    fn trait_item(&mut self) -> PResult<TraitItem> {
        self.expect_kw(K::Trait)?;
        let name = self.ident("a trait name")?;
        let generics = self.opt_generics()?;
        let bounds = if self.eat_punct(P::Colon).is_some() { self.bounds()? } else { Vec::new() };
        let items = self.members(true)?;
        Ok(TraitItem { name, generics, bounds, items })
    }

    /// `Impl ::= 'impl' Generics? ( Path GArgs? 'for' )? Type '{' ImplItem* '}'`.
    fn impl_item(&mut self) -> PResult<ImplItem> {
        self.expect_kw(K::Impl)?;
        let generics = self.opt_generics()?;
        let first = self.ty(TyPos::Inner)?;
        let (trait_ref, self_ty) = if self.eat_kw(K::For).is_some() {
            let span = first.span;
            let tr = match first.kind {
                TypeKind::Path(path) => TraitRef { path, args: None, span },
                TypeKind::Instance { path, args } => TraitRef { path, args: Some(*args), span },
                _ => return Err(self.err(codes::UNEXPECTED_TOKEN, span, "expected a trait name before `for`")),
            };
            if tr.path.prefix.is_none() && tr.path.name.name == "Drop" {
                self.report_unsupported(Unsupported::DropImpls, tr.span);
            }
            (Some(tr), self.ty(TyPos::Inner)?)
        } else {
            (None, first)
        };
        let items = self.members(false)?;
        Ok(ImplItem { generics, trait_ref, self_ty, items })
    }

    /// Whether the current token can start a member of a trait or impl.
    fn at_member_start(&self) -> bool {
        match self.kind() {
            T::Kw(K::Fn | K::Spec | K::Lemma | K::Partial | K::Type | K::Const | K::Pub) => true,
            T::Punct(P::Hash) => self.is_punct_at(1, P::LBracket),
            T::Ident(n) => n == "async" && self.is_kw_at(1, K::Fn),
            _ => false,
        }
    }

    /// `'{' TraitItem* '}'` or `'{' ImplItem* '}'`.
    fn members(&mut self, in_trait: bool) -> PResult<Vec<Item>> {
        self.expect_punct(P::LBrace)?;
        let mut items = Vec::new();
        while !self.is_punct(P::RBrace) {
            if self.at_eof() || (self.at_item_start() && !self.at_member_start()) {
                return Err(self.unexpected("`}`"));
            }
            let start = self.pos;
            match self.member(in_trait) {
                Ok(Some(item)) => items.push(item),
                Ok(None) => {}
                Err(Fatal) => self.recover_member(start),
            }
        }
        self.expect_punct(P::RBrace)?;
        Ok(items)
    }

    /// Skip the rest of a member after a fatal error: up to the next member at the member
    /// list's own brace depth, or up to (not including) the `}` that closes the list.
    fn recover_member(&mut self, start: usize) {
        let mut depth: usize = 0;
        for t in &self.toks[start..self.pos] {
            match t.kind {
                T::Punct(P::LBrace) => depth += 1,
                T::Punct(P::RBrace) => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
        let begin = self.pos;
        loop {
            match self.kind() {
                T::Eof => break,
                T::Punct(P::LBrace) => depth += 1,
                T::Punct(P::RBrace) if depth == 0 => break,
                T::Punct(P::RBrace) => depth -= 1,
                _ if depth == 0 && self.pos > begin && (self.at_member_start() || self.at_item_start()) => break,
                _ => {}
            }
            self.advance();
        }
        if self.pos == start && !self.at_eof() && !self.is_punct(P::RBrace) {
            self.advance();
        }
    }

    /// `TraitItem ::= Fn | SpecFn | Lemma`, `ImplItem ::= Attr* 'pub'? ( Fn | SpecFn | Lemma )`.
    /// Associated types and constants are refused (`E0232`).
    fn member(&mut self, in_trait: bool) -> PResult<Option<Item>> {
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
            T::Kw(K::Fn) => ItemKind::Fn(self.fn_item(None)?),
            T::Kw(K::Partial) if self.is_kw_at(1, K::Fn) => {
                let partial = self.bump();
                ItemKind::Fn(self.fn_item(Some(partial))?)
            }
            T::Kw(K::Spec) => ItemKind::SpecFn(self.spec_fn_item()?),
            T::Kw(K::Lemma) => ItemKind::Lemma(self.lemma_item(true)?),
            T::Kw(K::Type | K::Const) => {
                let span = self.span();
                self.report_unsupported(Unsupported::AssociatedItems, span);
                self.skip_item_body();
                return Ok(None);
            }
            T::Ident(n) if n == "async" && self.is_kw_at(1, K::Fn) => {
                let span = self.span();
                self.report_unsupported(Unsupported::AsyncAwait, span);
                self.skip_item_body();
                return Ok(None);
            }
            _ => {
                let what = if in_trait { "`fn`, `spec fn` or `lemma` in a trait" } else { "`fn`, `spec fn` or `lemma` in an impl" };
                return Err(self.unexpected(what));
            }
        };
        let span = self.sp(lo);
        let item = Item { doc: doc_comment(docs), attrs, vis, kind, span };
        if in_trait {
            if let Some(a) = item.attrs.first() {
                let span = a.span;
                self.report(codes::MODIFIER_NOT_ALLOWED, span, "attributes are not allowed on trait items");
            }
            if let Visibility::Pub(s) = item.vis {
                self.report(
                    codes::MODIFIER_NOT_ALLOWED,
                    s,
                    "trait items have the visibility of the trait; `pub` is not allowed on them",
                );
            }
        } else {
            self.check_attrs(&item, true);
        }
        Ok(Some(item))
    }

    /// `Generics?`: `'<' GParam ( ',' GParam )* ','? '>'`, `GParam ::= Ident ( ':' Bound
    /// ( '+' Bound )* )? | 'const' Ident ':' 'usize'`.
    fn opt_generics(&mut self) -> PResult<Option<Generics>> {
        if !self.is_punct(P::Lt) {
            return Ok(None);
        }
        let lo = self.bump().lo;
        let mut params = Vec::new();
        loop {
            let plo = self.span().lo;
            let kind = if self.eat_kw(K::Const).is_some() {
                let name = self.ident("a const parameter name")?;
                self.expect_punct(P::Colon)?;
                if !self.is_kw(K::Usize) {
                    return Err(self.unexpected("`usize` (a const parameter is an array length)"));
                }
                self.bump();
                GenericParamKind::Const { name }
            } else {
                let name = self.ident("a type parameter name")?;
                let bounds = if self.eat_punct(P::Colon).is_some() { self.bounds()? } else { Vec::new() };
                GenericParamKind::Type { name, bounds }
            };
            params.push(GenericParam { kind, span: self.sp(plo) });
            if self.eat_punct(P::Comma).is_none() || self.is_type_close() {
                break;
            }
        }
        self.expect_type_close()?;
        Ok(Some(Generics { params, span: self.sp(lo) }))
    }

    /// `Bound ( '+' Bound )*`.
    fn bounds(&mut self) -> PResult<Vec<Bound>> {
        let mut v = vec![self.bound()?];
        while self.eat_punct(P::Plus).is_some() {
            v.push(self.bound()?);
        }
        Ok(v)
    }

    /// `Bound ::= Path GArgs? | ( 'Fn' | 'FnMut' | 'FnOnce' ) '(' ( Type ( ',' Type )* )? ')'
    /// ( '->' Type )?`.
    fn bound(&mut self) -> PResult<Bound> {
        let lo = self.span().lo;
        if let T::Ident(n) = self.kind() {
            if let (Some(kind), true) = (FnTrait::lookup(n), self.is_punct_at(1, P::LParen)) {
                self.bump();
                self.bump();
                let mut params = Vec::new();
                if !self.is_punct(P::RParen) {
                    loop {
                        params.push(self.ty(TyPos::FnParam)?);
                        if self.eat_punct(P::Comma).is_none() {
                            break;
                        }
                    }
                }
                self.expect_punct(P::RParen)?;
                let ret = match self.eat_punct(P::Arrow) {
                    Some(_) => Some(Box::new(self.ty(TyPos::Return)?)),
                    None => None,
                };
                return Ok(Bound { kind: BoundKind::Fn { kind, params, ret }, span: self.sp(lo) });
            }
        }
        if matches!(self.kind(), T::Ident(n) if n == "dyn") {
            return Err(self.unsupported(Unsupported::DynTrait, self.span()));
        }
        let tr = self.trait_ref()?;
        Ok(Bound { kind: BoundKind::Trait(tr), span: self.sp(lo) })
    }

    /// `Path GArgs?` naming a trait.
    fn trait_ref(&mut self) -> PResult<TraitRef> {
        let lo = self.span().lo;
        let path = self.path()?;
        let args = if self.is_punct(P::Lt) { Some(self.generic_args()?) } else { None };
        Ok(TraitRef { path, args, span: self.sp(lo) })
    }

    /// `GArgs ::= '<' ( Type | Expr ) ( ',' ( Type | Expr ) )* ','? '>'`. An expression
    /// argument is an integer literal, a negated one or a block; a name is a type.
    fn generic_args(&mut self) -> PResult<GenericArgs> {
        let lo = self.expect_punct(P::Lt)?.lo;
        let mut args = Vec::new();
        loop {
            let arg = match self.kind() {
                T::Int(_) | T::Punct(P::Minus | P::LBrace) => {
                    GenericArg::Const(self.nested(|p| p.unary(Ctx::new(Mode::Exec)))?)
                }
                _ => GenericArg::Type(self.ty(TyPos::Inner)?),
            };
            args.push(arg);
            if self.eat_punct(P::Comma).is_none() || self.is_type_close() {
                break;
            }
        }
        self.expect_type_close()?;
        Ok(GenericArgs { args, span: self.sp(lo) })
    }

    /// `Fn ::= 'fn' Ident Generics? '(' ( SelfParam ','? )? Params? ')' ( '->' Type )?
    /// FnClause* ( Block | ';' )`, after `partial` if written. A function without a body is a
    /// contract declaration at the top level (see `check_role`) and a required method in a trait.
    fn fn_item(&mut self, partial: Option<Span>) -> PResult<FnItem> {
        self.expect_kw(K::Fn)?;
        let name = self.ident("a function name")?;
        let generics = self.opt_generics()?;
        let (self_param, params) = self.params(TyPos::ExecParam)?;
        let saved = self.receiver;
        self.receiver = self_param.is_some();
        let rest = self.fn_rest();
        self.receiver = saved;
        let (ret, clauses, body) = rest?;
        Ok(FnItem { constant: None, partial, name, generics, self_param, params, ret, clauses, body })
    }

    /// `( '->' Type )? FnClause* ( Block | ';' )`.
    fn fn_rest(&mut self) -> PResult<(Option<Type>, Vec<Clause>, Option<Block>)> {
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
        Ok((ret, clauses, body))
    }

    fn fn_body(&mut self) -> PResult<Block> {
        self.allow_result = false;
        self.in_old = false;
        self.allow_self = false;
        self.exec_block(Mode::Exec)
    }

    /// `SpecFn ::= 'spec' 'fn' Ident '(' Params? ')' '->' Type SpecFnClause* SpecBlock`, with
    /// generics and a receiver in 0.2. Without a body (`;`) it is a trait or impl member, or an
    /// uninterpreted spec function in a `.spec.mkt` file.
    fn spec_fn_item(&mut self) -> PResult<SpecFnItem> {
        self.expect_kw(K::Spec)?;
        self.expect_kw(K::Fn)?;
        let name = self.ident("a spec function name")?;
        let generics = self.opt_generics()?;
        let (self_param, params) = self.params(TyPos::SpecParam)?;
        let saved = self.receiver;
        self.receiver = self_param.is_some();
        let rest = self.spec_fn_rest();
        self.receiver = saved;
        let (ret, clauses, body) = rest?;
        Ok(SpecFnItem { name, generics, self_param, params, ret, clauses, body })
    }

    fn spec_fn_rest(&mut self) -> PResult<(Type, Vec<Clause>, Option<SpecExpr>)> {
        if !self.is_punct(P::Arrow) {
            return Err(self.unexpected("`->` and the result type of the spec fn"));
        }
        self.bump();
        let ret = self.ty(TyPos::SpecReturn)?;
        let clauses = self.clauses(ClauseOwner::SpecFn)?;
        // Without a body: a trait or impl member, or (at the top level of a `.spec.mkt` file,
        // see `check_role`) an uninterpreted spec function (ch. 04 §9.12 H4).
        if self.eat_punct(P::Semi).is_some() {
            return Ok((ret, clauses, None));
        }
        if !self.is_punct(P::LBrace) {
            return Err(self.unexpected("a clause or the `{` of the spec fn body"));
        }
        let body = self.spec_root(|p| {
            let lo = p.span().lo;
            let b = p.spec_block()?;
            Ok(Expr { kind: ExprKind::Block(b), span: p.sp(lo) })
        })?;
        Ok((ret, clauses, Some(body)))
    }

    /// `Lemma ::= 'lemma' Ident '(' Params? ')' LemmaClause* ProofBlock`, with generics and a
    /// receiver in 0.2, and without a proof (`;`) in a trait or impl.
    fn lemma_item(&mut self, member: bool) -> PResult<LemmaItem> {
        self.expect_kw(K::Lemma)?;
        let name = self.ident("a lemma name")?;
        let generics = self.opt_generics()?;
        let (self_param, params) = self.params(TyPos::SpecParam)?;
        let saved = self.receiver;
        self.receiver = self_param.is_some();
        let rest = self.lemma_rest(member);
        self.receiver = saved;
        let (clauses, body) = rest?;
        Ok(LemmaItem { name, generics, self_param, params, clauses, body })
    }

    fn lemma_rest(&mut self, member: bool) -> PResult<(Vec<Clause>, Option<ProofBlock>)> {
        if self.is_punct(P::Arrow) {
            return Err(self.err(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                "a lemma has no return value; state its conclusion with `ensures`",
            ));
        }
        let clauses = self.clauses(ClauseOwner::Lemma)?;
        if member && self.eat_punct(P::Semi).is_some() {
            return Ok((clauses, None));
        }
        if !self.is_punct(P::LBrace) {
            return Err(self.unexpected("a clause or the `{` of the lemma body"));
        }
        Ok((clauses, Some(self.proof_block()?)))
    }

    /// `Axiom ::= 'axiom' Ident '(' Params? ')' AxiomClause* ';'`.
    fn axiom_item(&mut self) -> PResult<AxiomItem> {
        self.expect_kw(K::Axiom)?;
        let name = self.ident("an axiom name")?;
        let generics = self.opt_generics()?;
        let (self_param, params) = self.params(TyPos::SpecParam)?;
        if let Some(sp) = self_param {
            self.report(codes::MISPLACED_SELF, sp.span, "an axiom has no receiver");
        }
        let clauses = self.clauses(ClauseOwner::Axiom)?;
        if self.is_punct(P::LBrace) {
            return Err(self.err(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                "an axiom has no body; end it with `;` (or make it a `lemma` and prove it)",
            ));
        }
        self.expect_punct(P::Semi)?;
        Ok(AxiomItem { name, generics, params, clauses })
    }

    /// `'(' ( SelfParam ','? )? Params? ')'`, `Params ::= Param ( ',' Param )* ','?`. The
    /// grammar admits a receiver on any function; that it belongs to a member of an impl or
    /// trait is checked by the front end.
    fn params(&mut self, pos: TyPos) -> PResult<(Option<SelfParam>, Vec<Param>)> {
        self.expect_punct(P::LParen)?;
        let self_param = self.self_param()?;
        if self_param.is_some() {
            if self.eat_punct(P::Comma).is_none() && !self.is_punct(P::RParen) {
                return Err(self.unexpected("`,` or `)` after the receiver"));
            }
        }
        let mut params = Vec::new();
        while !self.is_punct(P::RParen) {
            params.push(self.param(pos)?);
            if self.eat_punct(P::Comma).is_none() {
                break;
            }
        }
        self.expect_punct(P::RParen)?;
        Ok((self_param, params))
    }

    /// `SelfParam ::= 'self' | '&' 'self' | '&' 'mut' 'self'`, if one is next.
    fn self_param(&mut self) -> PResult<Option<SelfParam>> {
        let lo = self.span().lo;
        let (kind, n) = if self.is_kw(K::SelfValue) {
            (SelfKind::Value, 1)
        } else if self.is_punct(P::And) && self.is_kw_at(1, K::SelfValue) {
            (SelfKind::Ref, 2)
        } else if self.is_punct(P::And) && self.is_kw_at(1, K::Mut) && self.is_kw_at(2, K::SelfValue) {
            (SelfKind::RefMut, 3)
        } else {
            return Ok(None);
        };
        for _ in 0..n {
            self.bump();
        }
        if self.is_punct(P::Colon) {
            return Err(self.err(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                "a receiver is written `self`, `&self` or `&mut self`, without a type",
            ));
        }
        Ok(Some(SelfParam { kind, span: self.sp(lo) }))
    }

    /// `Param ::= 'ghost'? Ident ':' Type`.
    fn param(&mut self, pos: TyPos) -> PResult<Param> {
        let lo = self.span().lo;
        if self.is_kw(K::Mut) {
            return Err(self.err(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                "parameters are immutable bindings; to change an owned argument, move it into a \
                 `let mut`",
            ));
        }
        if self.is_punct(P::LParen) {
            return Err(self.err(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                "a parameter is a name; destructure a tuple with `let` in the body",
            ));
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
            if self.at_writes_clause() {
                let c = self.writes_clause(owner)?;
                out.push(c);
                continue;
            }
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
                K::Ensures => ClauseKind::Ensures(self.clause_expr(owner.has_result())?),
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
                    let mut effects = Vec::new();
                    let mut names = BTreeSet::new();
                    loop {
                        let e = self.ident("an effect name")?;
                        if FUTURE_EFFECTS.contains(&e.name.as_str()) {
                            let msg = format!("not supported in 0.2: effect `{}`", e.name);
                            self.report(Unsupported::Effect.code(), e.span, msg);
                        } else if !EFFECTS.contains(&e.name.as_str()) {
                            self.report(
                                codes::BAD_EFFECT,
                                e.span,
                                format!(
                                    "unknown effect `{}`; the effects are `io`, `alloc`, `fs`, `net`, \
                                     `time`, `rand`, `env` and `thread`",
                                    e.name
                                ),
                            );
                        }
                        if !names.insert(self.spelling(e.span)) {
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

    /// A built-in type name (an integer type, `bool` or `Option`) followed by `::` and an
    /// identifier other than the integer bounds `MIN` and `MAX`: the first segment of a path.
    fn at_builtin_type_path(&self) -> bool {
        let T::Kw(k) = self.kind() else { return false };
        let k = *k;
        if !(k.int_type().is_some() || matches!(k, K::Bool | K::OptionTy)) {
            return false;
        }
        self.is_punct_at(1, P::ColonColon)
            && match self.kind_at(2) {
                T::Ident(n) => !(k.int_type().is_some() && (n == "MIN" || n == "MAX")),
                _ => false,
            }
    }

    /// The text of the current keyword token.
    fn kind_kw_str(&self) -> String {
        match self.kind() {
            T::Kw(k) => k.as_str().to_string(),
            _ => unreachable!("called on a keyword"),
        }
    }

    /// `writes Ident [` in clause position. `writes` is not a keyword; in that position an
    /// identifier cannot continue anything else.
    fn at_writes_clause(&self) -> bool {
        matches!(self.kind(), T::Ident(n) if n == "writes")
            && matches!(self.kind_at(1), T::Ident(_))
            && self.is_punct_at(2, P::LBracket)
    }

    /// [0.2] `'writes' Ident '[' SpecExpr '..' SpecExpr ']'` (ch. 04 §9.12 H3): the window
    /// clause of a host record, legal on a `fn` only.
    fn writes_clause(&mut self, owner: ClauseOwner) -> PResult<Clause> {
        let kw_span = self.bump();
        if owner != ClauseOwner::Fn {
            self.report(
                codes::CLAUSE_NOT_ALLOWED,
                kw_span,
                format!("{} takes no `writes` clause", owner.describe()),
            );
        }
        let buf = self.ident("the name of the written buffer")?;
        self.expect_punct(P::LBracket)?;
        let lo = self.clause_expr(false)?;
        self.expect_punct(P::DotDot)?;
        let hi = self.clause_expr(false)?;
        self.expect_punct(P::RBracket)?;
        Ok(Clause { kind: ClauseKind::Writes { buf, lo, hi }, span: self.sp(kw_span.lo) })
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

    /// `Struct ::= 'struct' Ident Generics? '{' ( Field ( ',' Field )* ','? )? '}'
    /// ( 'invariant' '|' Ident '|' SpecExpr )? | 'struct' Ident Generics? '(' Type ( ',' Type )*
    /// ','? ')' ';'`.
    fn struct_item(&mut self) -> PResult<StructItem> {
        self.expect_kw(K::Struct)?;
        let name = self.ident("a struct name")?;
        let generics = self.opt_generics()?;
        if self.eat_punct(P::LParen).is_some() {
            let mut elems = Vec::new();
            loop {
                elems.push(self.ty(TyPos::Field)?);
                if self.eat_punct(P::Comma).is_none() || self.is_punct(P::RParen) {
                    break;
                }
            }
            self.expect_punct(P::RParen)?;
            self.expect_punct(P::Semi)?;
            return Ok(StructItem { name, generics, fields: Vec::new(), tuple: Some(elems), invariant: None });
        }
        if self.is_punct(P::Semi) {
            return Err(self.err(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                "expected `{`; a struct without fields is written `struct S {}`",
            ));
        }
        self.expect_punct(P::LBrace)?;
        let fields = self.field_decls()?;
        self.expect_punct(P::RBrace)?;
        let invariant = if self.is_kw(K::Invariant) { Some(self.struct_invariant()?) } else { None };
        Ok(StructItem { name, generics, fields, tuple: None, invariant })
    }

    /// `( Field ( ',' Field )* ','? )?` up to (not including) `}`; `Field ::= 'pub'? Ident ':'
    /// Type`.
    fn field_decls(&mut self) -> PResult<Vec<FieldDecl>> {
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
        Ok(fields)
    }

    /// `'invariant' '|' Ident '|' SpecExpr`. The predicate has no terminator: it ends where
    /// the next item begins, since no item starts with a token that continues an expression.
    fn struct_invariant(&mut self) -> PResult<StructInvariant> {
        let lo = self.expect_kw(K::Invariant)?.lo;
        if self.is_punct(P::OrOr) {
            return Err(self.err(
                codes::UNEXPECTED_TOKEN,
                self.span(),
                "a struct invariant names the struct value: `invariant |s| …`",
            ));
        }
        self.expect_punct(P::Or)?;
        let binder = self.ident("the name of the struct value")?;
        self.expect_punct(P::Or)?;
        let saved = (self.allow_result, self.allow_self);
        self.allow_result = false;
        self.allow_self = false;
        let pred = self.spec_root(|p| p.expr(Ctx::new(Mode::Spec)));
        (self.allow_result, self.allow_self) = saved;
        Ok(StructInvariant { binder, pred: pred?, span: self.sp(lo) })
    }

    /// `Enum ::= 'enum' Ident Generics? '{' Variant ( ',' Variant )* ','? '}'`,
    /// `Variant ::= Ident ( '(' Type ( ',' Type )* ','? ')' | '{' Field ( ',' Field )* ','? '}' )?`.
    fn enum_item(&mut self) -> PResult<EnumItem> {
        self.expect_kw(K::Enum)?;
        let name = self.ident("an enum name")?;
        let generics = self.opt_generics()?;
        let open = self.expect_punct(P::LBrace)?;
        let mut variants = Vec::new();
        while !self.is_punct(P::RBrace) {
            let vlo = self.span().lo;
            let v = self.ident("a variant name")?;
            let fields = if self.is_punct(P::LParen) {
                let open = self.bump();
                let mut tys = Vec::new();
                while !self.is_punct(P::RParen) {
                    tys.push(self.ty(TyPos::Field)?);
                    if self.eat_punct(P::Comma).is_none() {
                        break;
                    }
                }
                let close = self.expect_punct(P::RParen)?;
                if tys.is_empty() {
                    self.report(codes::UNEXPECTED_TOKEN, open.to(close), "a tuple variant has at least one field; a variant without fields is written `V`");
                }
                VariantFields::Tuple(tys)
            } else if self.is_punct(P::LBrace) {
                let open = self.bump();
                let fs = self.field_decls()?;
                let close = self.expect_punct(P::RBrace)?;
                if fs.is_empty() {
                    self.report(codes::UNEXPECTED_TOKEN, open.to(close), "a variant with named fields has at least one; a variant without fields is written `V`");
                }
                VariantFields::Named(fs)
            } else {
                VariantFields::Unit
            };
            if self.is_punct(P::Eq) {
                return Err(self.err(
                    codes::UNEXPECTED_TOKEN,
                    self.span(),
                    "explicit discriminants do not exist",
                ));
            }
            variants.push(Variant { name: v, fields, span: self.sp(vlo) });
            if self.eat_punct(P::Comma).is_none() {
                break;
            }
        }
        let close = self.expect_punct(P::RBrace)?;
        if variants.is_empty() {
            self.report(codes::EMPTY_ENUM, open.to(close), "an enum needs at least one variant");
        }
        Ok(EnumItem { name, generics, variants })
    }

    /// `TypeAlias ::= 'type' Ident Generics? '=' Type ( 'where' SpecExpr )? ';'
    /// | 'type' Ident Generics? '=' FnType FnClause* ';'`.
    fn type_alias_item(&mut self) -> PResult<TypeAliasItem> {
        self.expect_kw(K::Type)?;
        let name = self.ident("a type name")?;
        let generics = self.opt_generics()?;
        self.expect_punct(P::Eq)?;
        let ty = self.ty(TyPos::Alias)?;
        let clauses = if matches!(ty.kind, TypeKind::Fn(_)) {
            let saved = (self.allow_result, self.allow_self);
            self.allow_self = false;
            let r = self.clauses(ClauseOwner::FnType);
            (self.allow_result, self.allow_self) = saved;
            r?
        } else {
            Vec::new()
        };
        let refinement = match clauses.is_empty().then(|| self.eat_kw(K::Where)).flatten() {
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
        Ok(TypeAliasItem { name, generics, ty, refinement, clauses })
    }

    /// `Const ::= 'const' Ident ':' Type '=' Expr ';'`; in 0.2 the initializer may be a string
    /// literal (a constant of type `str`, ch. 01 §8.1).
    fn const_item(&mut self) -> PResult<ConstItem> {
        self.expect_kw(K::Const)?;
        let name = self.ident("a constant name")?;
        self.expect_punct(P::Colon)?;
        let ty = self.ty(TyPos::Const)?;
        self.expect_punct(P::Eq)?;
        let value = match self.kind().clone() {
            T::Str(s) if self.is_punct_at(1, P::Semi) => {
                let span = self.bump();
                Expr { kind: ExprKind::Str(StrLit { bytes: s.bytes, text: self.text(span) }), span }
            }
            _ => self.expr(Ctx::new(Mode::Exec))?,
        };
        self.expect_punct(P::Semi)?;
        Ok(ConstItem { name, ty, value })
    }

    /// `Example ::= 'example' Path '(' ( ExArg ( ',' ExArg )* ','? )? ')'
    ///              ( ( 'admits' | 'forbids' | '==' | '!=' ) SpecExpr )? ';'`.
    fn example_item(&mut self) -> PResult<ExampleItem> {
        self.expect_kw(K::Example)?;
        let callee = self.path()?;
        self.expect_punct(P::LParen)?;
        let mut args = Vec::new();
        while !self.is_punct(P::RParen) {
            let lo = self.span().lo;
            // A closed example supplies the same literal loans as an executable call.
            // Keep ordinary specification expressions and the after-value grammar unchanged.
            let before = if matches!(self.kind(), T::Str(_)) && matches!(self.kind_at(1), T::Punct(P::Comma | P::RParen)) {
                self.spec_root(|p| p.arg(Mode::Spec).map(|a| a.expr))?
            } else {
                self.stmt_spec_root(false)?
            };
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
            T::Ident(n) if n == "admits" => Some(ExampleCmp::Admits),
            T::Ident(n) if n == "forbids" => Some(ExampleCmp::Forbids),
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

    /// `Use ::= 'use' ( 'std' '::' )? Ident '::' UseNames ';'`.
    fn use_item(&mut self) -> PResult<UseItem> {
        self.expect_kw(K::Use)?;
        let mut module = self.ident("a module name")?;
        self.expect_punct(P::ColonColon)?;
        if module.name == "std" && matches!(self.kind(), T::Ident(_)) && self.is_punct_at(1, P::ColonColon) {
            let sub = self.ident("a standard library module name")?;
            module = Ident { name: format!("std::{}", sub.name), span: module.span.to(sub.span) };
            self.bump();
        }
        let names = if let Some(open) = self.eat_punct(P::LBrace) {
            let mut names = vec![self.ident("an item name in the import group")?];
            while self.eat_punct(P::Comma).is_some() && !self.is_punct(P::RBrace) {
                names.push(self.ident("an item name in the import group")?);
            }
            let span = open.to(self.expect_punct(P::RBrace)?);
            UseNames::Group { names, span }
        } else {
            UseNames::One(self.ident("an item name or `{...}`")?)
        };
        if self.is_punct(P::ColonColon) {
            return Err(self.unsupported(Unsupported::NestedModules, self.span()));
        }
        self.expect_punct(P::Semi)?;
        Ok(UseItem { module, names })
    }

    /// The only three-part spelling in 0.2 qualifies a module of the toolchain
    /// library (ch. 05 §11.4). Keep the qualifier until resolution so a local
    /// module with the same name cannot stand in for a library module.
    fn qualified_item(&mut self, first: Ident, second: Ident) -> PResult<(Ident, Ident)> {
        let another = |p: &Self| p.is_punct(P::ColonColon) && matches!(p.kind_at(1), T::Ident(_));
        if !another(self) {
            return Ok((first, second));
        }
        if first.name != "std" {
            return Err(self.unsupported(Unsupported::NestedModules, self.span()));
        }
        self.bump();
        let item = self.ident("an item name")?;
        if another(self) {
            return Err(self.unsupported(Unsupported::NestedModules, self.span()));
        }
        let module = Ident { name: format!("std::{}", second.name), span: first.span.to(second.span) };
        Ok((module, item))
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

    /// `Path ::= Ident ( '::' Ident )?`. In 0.2 the first segment may be `Self`, or the name of
    /// a built-in type before `::` (`u64::cmp`, `Option::map`): the associated functions and
    /// trait methods of the types `std` implements traits for (ch. 01 §8.5, ch. 05 §11.2).
    fn path(&mut self) -> PResult<Path> {
        let first = if self.is_kw(K::SelfType) {
            let span = self.bump();
            Ident { name: "Self".to_string(), span }
        } else if self.at_builtin_type_path() {
            let name = self.kind_kw_str();
            let span = self.bump();
            Ident { name, span }
        } else {
            self.ident("a name")?
        };
        if self.is_punct(P::ColonColon) && matches!(self.kind_at(1), T::Ident(_)) {
            self.bump();
            let name = self.ident("a name")?;
            let (first, name) = self.qualified_item(first, name)?;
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
                    let first = self.ty(TyPos::Inner)?;
                    if !self.is_punct(P::Comma) {
                        return Err(self.err(
                            codes::UNEXPECTED_TOKEN,
                            self.sp(lo),
                            "parenthesised types do not exist; a tuple type has two or more elements",
                        ));
                    }
                    let mut elems = vec![first];
                    while self.eat_punct(P::Comma).is_some() {
                        if self.is_punct(P::RParen) {
                            break;
                        }
                        elems.push(self.ty(TyPos::Inner)?);
                    }
                    self.expect_punct(P::RParen)?;
                    if elems.len() < 2 {
                        return Err(self.err(
                            codes::UNEXPECTED_TOKEN,
                            self.sp(lo),
                            "a tuple type has two or more elements; one-element tuples do not exist",
                        ));
                    }
                    TypeKind::Tuple(elems)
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
            // `*const`, `impl` and `trait` also start items: consume them so that recovery does
            // not resume at them.
            T::Punct(P::Star) => {
                let s = self.bump();
                if self.eat_kw(K::Const).is_none() {
                    self.eat_kw(K::Mut);
                }
                return Err(self.unsupported(Unsupported::RawPointers, s));
            }
            T::Kw(K::Fn) => TypeKind::Fn(self.fn_type(None)?),
            T::Kw(K::Partial) if self.is_kw_at(1, K::Fn) => {
                let partial = self.bump();
                TypeKind::Fn(self.fn_type(Some(partial))?)
            }
            T::Kw(K::Impl | K::Trait) => {
                let s = self.bump();
                return Err(self.unsupported(Unsupported::Traits, s));
            }
            T::Kw(K::SelfType) => {
                let s = self.bump();
                if self.is_punct(P::ColonColon) {
                    return Err(self.unsupported(Unsupported::AssociatedItems, s));
                }
                TypeKind::SelfType
            }
            T::Kw(K::Str) => {
                self.bump();
                TypeKind::Str
            }
            T::Kw(K::Char) => return Err(self.unsupported(Unsupported::CharType, self.span())),
            T::Kw(K::F32 | K::F64) => {
                return Err(self.unsupported(Unsupported::FloatingPoint, self.span()))
            }
            T::Kw(K::Isize) => return Err(self.unsupported(Unsupported::WideIntegers, self.span())),
            T::Ident(name) if name == "dyn" && matches!(self.kind_at(1), T::Ident(_) | T::Kw(K::SelfType)) => {
                return Err(self.unsupported(Unsupported::DynTrait, self.span()))
            }
            T::Ident(_) => {
                let path = self.path()?;
                if pos != TyPos::Cast && self.is_punct(P::Lt) {
                    let args = self.generic_args()?;
                    TypeKind::Instance { path, args: Box::new(args) }
                } else {
                    TypeKind::Path(path)
                }
            }
            _ => return Err(self.unexpected("a type")),
        };
        Ok(Type { kind, span: self.sp(lo) })
    }

    /// `FnType ::= 'fn' '(' ( FnTypeParam ( ',' FnTypeParam )* ','? )? ')' ( '->' Type )?`,
    /// `FnTypeParam ::= ( Ident ':' )? Type`, after `partial` if written.
    fn fn_type(&mut self, partial: Option<Span>) -> PResult<FnType> {
        self.expect_kw(K::Fn)?;
        self.expect_punct(P::LParen)?;
        let mut params = Vec::new();
        while !self.is_punct(P::RParen) {
            let lo = self.span().lo;
            let name = if matches!(self.kind(), T::Ident(_)) && self.is_punct_at(1, P::Colon) {
                let n = self.ident("a parameter name")?;
                self.bump();
                Some(n)
            } else {
                None
            };
            let ty = self.ty(TyPos::FnParam)?;
            params.push(FnTypeParam { name, ty, span: self.sp(lo) });
            if self.eat_punct(P::Comma).is_none() {
                break;
            }
        }
        self.expect_punct(P::RParen)?;
        let ret = match self.eat_punct(P::Arrow) {
            Some(_) => Some(Box::new(self.ty(TyPos::Return)?)),
            None => None,
        };
        Ok(FnType { partial, params, ret })
    }

    /// A reference type is legal only as the outermost type of an exec function parameter
    /// (ch. 01 §3, §4.3 rule 1), and in 0.2 of a closure, function type or `Fn` bound
    /// parameter.
    fn check_ref_pos(&mut self, pos: TyPos, amp: Span) {
        match pos {
            TyPos::ExecParam | TyPos::FnParam => {}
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
            T::Kw(K::Let) => self.let_stmt(mode)?,
            T::Kw(K::Ghost) => StmtKind::GhostLet(self.ghost_let()?),
            T::Kw(K::While) => StmtKind::While(self.while_stmt(mode, false, None)?),
            T::Kw(K::Loop) => StmtKind::Loop(self.loop_stmt(mode, None)?),
            T::Kw(K::For) => StmtKind::For(self.for_stmt(mode, None)?),
            T::Label(_) if self.is_punct_at(1, P::Colon) => {
                let label = self.label_def()?;
                match self.kind() {
                    T::Kw(K::While) => StmtKind::While(self.while_stmt(mode, false, Some(label))?),
                    T::Kw(K::Loop) => StmtKind::Loop(self.loop_stmt(mode, Some(label))?),
                    T::Kw(K::For) => StmtKind::For(self.for_stmt(mode, Some(label))?),
                    _ => {
                        // Refused; the statement after the label is parsed on its own.
                        self.report_unsupported(Unsupported::NonLoopLabels, label.span);
                        return self.stmt(mode);
                    }
                }
            }
            T::Punct(P::Hash) => {
                let attr = self.attr()?;
                let label = match self.kind() {
                    T::Label(_) if self.is_punct_at(1, P::Colon) => Some(self.label_def()?),
                    _ => None,
                };
                if attr.name.name != "unroll" || !attr.args.is_empty() || !self.is_kw(K::While) {
                    return Err(self.err(
                        codes::BAD_ATTRIBUTE,
                        attr.span,
                        "expected one `#[unroll]` immediately before `while`",
                    ));
                }
                StmtKind::While(self.while_stmt(mode, true, label)?)
            }
            T::Kw(k @ (K::Break | K::Continue)) => {
                let is_break = *k == K::Break;
                self.bump();
                let label = match self.kind().clone() {
                    T::Label(name) => Some(Label { name, span: self.bump() }),
                    _ => None,
                };
                self.semi()?;
                if is_break {
                    StmtKind::Break(label)
                } else {
                    StmtKind::Continue(label)
                }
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

    /// The left operand of an assignment: a path (or `self`) followed by field selections,
    /// tuple fields, indexing and `*`.
    fn check_assign_place(&mut self, e: &Expr) {
        fn is_place(e: &Expr) -> bool {
            match &e.kind {
                ExprKind::Path(_) | ExprKind::SelfValue => true,
                ExprKind::Field { base, .. }
                | ExprKind::Index { base, .. }
                | ExprKind::TupleField { base, .. } => is_place(base),
                ExprKind::Deref(inner) => is_place(inner),
                ExprKind::Paren(inner) if matches!(inner.kind, ExprKind::Deref(_)) => is_place(inner),
                _ => false,
            }
        }
        if is_place(e) {
            return;
        }
        // `if c { … } *p = v;`: by ch. 01 §2.3 the `if` continues through the infix `*`.
        let after_block = matches!(
            &e.kind,
            ExprKind::Binary { op: BinaryOp::Mul, lhs, .. }
                if matches!(lhs.kind, ExprKind::If(_) | ExprKind::Match(_) | ExprKind::Block(_))
        );
        let msg = if after_block {
            "the left operand of an assignment must be a place; the `if`, `match` or block before \
             this `*` continues as a multiplication (ch. 01 §2.3): end that statement with `;` to \
             assign through `*`"
        } else {
            "the left operand of an assignment must be a place: a variable followed by field \
             selections and indexing"
        };
        self.report(codes::NOT_A_PLACE, e.span, msg);
    }

    /// The operand of a borrow: a borrowable place (ch. 01 §4.3 rule 3, replaced by §8.10): a
    /// path (or `self`) followed by field selections, tuple fields, indexing, `*`, and at most
    /// one final subslice.
    fn check_borrow_place(&mut self, e: &Expr) {
        if matches!(&e.kind, ExprKind::Call(call) if call.is_scratch_bytes()) { return; }
        fn walk(e: &Expr) -> bool {
            match &e.kind {
                ExprKind::Path(_) | ExprKind::SelfValue => true,
                ExprKind::Field { base, .. }
                | ExprKind::Index { base, .. }
                | ExprKind::TupleField { base, .. } => walk(base),
                ExprKind::Deref(inner) => walk(inner),
                ExprKind::Paren(inner) if matches!(inner.kind, ExprKind::Deref(_)) => walk(inner),
                _ => false,
            }
        }
        let ok = match &e.kind {
            ExprKind::Subslice { base, .. } => walk(base),
            _ => walk(e),
        };
        if !ok {
            self.report(
                codes::NOT_A_PLACE,
                e.span,
                "the operand of a borrow must be a place: a variable followed by field selections, \
                 tuple fields, indexing, `*` and at most one final subslice",
            );
        }
    }

    fn binding_name(&mut self) -> PResult<Ident> {
        if self.is_punct(P::LParen) {
            return Err(self.err(
                codes::BAD_PATTERN,
                self.span(),
                "this binding is one name; destructuring is only for executable `let`",
            ));
        }
        self.ident("a variable name")
    }

    /// `'let' 'mut'? Ident ( ':' Type )? '=' Expr ';'` and, in 0.2,
    /// `'let' Pattern ( ':' Type )? '=' Expr ( 'else' Block )? ';'`.
    fn let_stmt(&mut self, mode: Mode) -> PResult<StmtKind> {
        self.expect_kw(K::Let)?;
        let plain = matches!(
            (self.kind(), self.kind_at(1), self.kind_at(2)),
            (T::Ident(_), T::Punct(P::Colon | P::Eq | P::Semi), _)
                | (T::Kw(K::Mut), T::Ident(_), T::Punct(P::Colon | P::Eq | P::Semi))
        );
        let (mutable, name, pattern) = if plain {
            let mutable = self.eat_kw(K::Mut);
            (mutable, Some(self.ident("a variable name")?), None)
        } else {
            (None, None, Some(self.pattern_top(PatPos::Let)?))
        };
        let ty = match self.eat_punct(P::Colon) {
            Some(_) => Some(self.ty(TyPos::Let)?),
            None => None,
        };
        self.let_eq()?;
        if self.is_punct(P::And) || self.is_punct(P::AndAnd) {
            return Err(self.unsupported(Unsupported::LocalReferences, self.span()));
        }
        let init = self.expr(Ctx::new(mode))?;
        let else_block = match self.eat_kw(K::Else) {
            Some(_) => Some(self.exec_block(mode)?),
            None => None,
        };
        self.semi()?;
        Ok(match (name, pattern) {
            (Some(name), _) if else_block.is_none() => StmtKind::Let(LetStmt { mutable, name, ty, init }),
            (Some(name), _) => {
                let span = mutable.map_or(name.span, |m| m.to(name.span));
                let pattern = Pattern { kind: PatternKind::Binding { mutable, name }, span };
                StmtKind::LetPattern(Box::new(LetPatternStmt { pattern, ty, init, else_block }))
            }
            (None, Some(pattern)) => StmtKind::LetPattern(Box::new(LetPatternStmt { pattern, ty, init, else_block })),
            (None, None) => return Err(self.unexpected("a pattern")),
        })
    }

    /// `Label ::= '\'' Ident ':'` at the current token.
    fn label_def(&mut self) -> PResult<Label> {
        let T::Label(name) = self.kind().clone() else {
            return Err(self.unexpected("a label"));
        };
        let span = self.bump();
        self.expect_punct(P::Colon)?;
        Ok(Label { name, span })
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

    /// `While ::= ( '#' '[' 'unroll' ']' )? Label? 'while' Cond LoopClause* Block`, and
    /// `while let Pattern = Expr …` (ch. 01 §8.2).
    fn while_stmt(&mut self, mode: Mode, unroll: bool, label: Option<Label>) -> PResult<WhileStmt> {
        self.expect_kw(K::While)?;
        let let_pattern = self.let_condition()?;
        let cond = self.cond(mode)?;
        let (clauses, body) = self.loop_rest(mode)?;
        Ok(WhileStmt { unroll, label, let_pattern, cond, clauses, body })
    }

    /// The `let Pattern =` of `if let` and `while let`, if written.
    fn let_condition(&mut self) -> PResult<Option<Box<Pattern>>> {
        if self.eat_kw(K::Let).is_none() {
            return Ok(None);
        }
        let p = self.pattern_top(PatPos::Arm)?;
        self.expect_punct(P::Eq)?;
        Ok(Some(Box::new(p)))
    }

    /// `LoopClause* Block` of a loop.
    fn loop_rest(&mut self, mode: Mode) -> PResult<(Vec<Clause>, Block)> {
        let saved = self.allow_result;
        self.allow_result = false;
        let clauses = self.clauses(ClauseOwner::Loop);
        self.allow_result = saved;
        let clauses = clauses?;
        if !self.is_punct(P::LBrace) {
            return Err(self.unexpected("`invariant`, `decreases` or the `{` of the loop body"));
        }
        let body = self.exec_block(mode)?;
        Ok((clauses, body))
    }

    /// `Label? 'loop' LoopClause* Block`.
    fn loop_stmt(&mut self, mode: Mode, label: Option<Label>) -> PResult<LoopStmt> {
        self.expect_kw(K::Loop)?;
        let (clauses, body) = self.loop_rest(mode)?;
        Ok(LoopStmt { label, clauses, body })
    }

    /// `Label? 'for' ForPat 'in' Expr LoopClause* Block`.
    fn for_stmt(&mut self, mode: Mode, label: Option<Label>) -> PResult<ForStmt> {
        self.expect_kw(K::For)?;
        let pat = self.for_pat()?;
        self.expect_kw(K::In)?;
        let iter = self.for_iter(mode)?;
        let (clauses, body) = self.loop_rest(mode)?;
        Ok(ForStmt { label, pat, iter, clauses, body })
    }

    /// `ForPat ::= Ident | '(' Ident ( ',' Ident )* ')' | '_'`.
    fn for_pat(&mut self) -> PResult<ForPat> {
        let lo = self.span().lo;
        let kind = match self.kind() {
            T::Kw(K::Underscore) => {
                self.bump();
                ForPatKind::Wildcard
            }
            T::Punct(P::LParen) => {
                self.bump();
                let mut names = vec![self.ident("a loop variable")?];
                while self.eat_punct(P::Comma).is_some() {
                    names.push(self.ident("a loop variable")?);
                }
                self.expect_punct(P::RParen)?;
                ForPatKind::Tuple(names)
            }
            _ => ForPatKind::Name(self.ident("a loop variable, `(…)` or `_`")?),
        };
        Ok(ForPat { kind, span: self.sp(lo) })
    }

    /// The sequence of a `for` loop: `lo..hi`, `lo..=hi`, `&place`, `&mut place`, or an
    /// expression, with struct literals disallowed in undelimited position.
    fn for_iter(&mut self, mode: Mode) -> PResult<ForIter> {
        if self.is_punct(P::LBrace) {
            return Err(self.err(
                codes::BLOCK_CONDITION,
                self.span(),
                "a block used as the sequence of a `for` loop must be parenthesised",
            ));
        }
        let ctx = Ctx { mode, no_struct: true, no_bar: false };
        if self.is_punct(P::AndAnd) {
            return Err(self.unsupported(Unsupported::StoredReferences, self.span()));
        }
        if self.is_punct(P::And) {
            let lo = self.bump().lo;
            let kind = if self.eat_kw(K::Mut).is_some() { BorrowKind::Mut } else { BorrowKind::Shared };
            let place = self.borrow_operand(ctx)?;
            self.check_borrow_place(&place);
            return Ok(ForIter::Borrow { kind, place: Box::new(place), span: self.sp(lo) });
        }
        let lo_e = self.expr(ctx)?;
        let inclusive = match self.kind() {
            T::Punct(P::DotDot) => false,
            T::Punct(P::DotDotEq) => true,
            _ => return Ok(ForIter::Expr(Box::new(lo_e))),
        };
        self.bump();
        let hi = self.expr(ctx)?;
        Ok(ForIter::Range { lo: Box::new(lo_e), hi: Box::new(hi), inclusive })
    }

    /// The operand of a borrow, where a final subslice is legal.
    fn borrow_operand(&mut self, ctx: Ctx) -> PResult<Expr> {
        let saved = self.subslice_depth;
        self.subslice_depth = Some(self.depth + 1);
        let r = self.expr(ctx);
        self.subslice_depth = saved;
        r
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
            T::Ident(_) | T::Kw(K::SelfType) => {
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
            let pattern = self.pattern_top(PatPos::Arm)?;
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
                "a borrow `&…` is only allowed as an argument of an executable call or as the \
                 sequence of a `for` loop",
            )),
            T::Punct(P::Star) => {
                self.bump();
                let operand = self.nested(|p| p.unary(ctx))?;
                Ok(Expr { kind: ExprKind::Deref(Box::new(operand)), span: self.sp(lo) })
            }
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
            let suffix = match self.kind() {
                T::Punct(p @ (P::Dot | P::LBracket | P::Question | P::At)) => *p,
                _ => return Ok(e),
            };
            length += 1;
            if self.depth + length > MAX_NESTING {
                return Err(self.too_deep());
            }
            e = match suffix {
                P::Dot => self.dot_suffix(ctx, e, lo)?,
                P::LBracket => self.index_suffix(ctx, e, lo)?,
                P::Question => {
                    let q = self.bump();
                    if ctx.mode == Mode::Spec {
                        self.report(codes::EXEC_ONLY_IN_SPEC, q, "`?` is not a specification expression");
                    }
                    Expr { kind: ExprKind::Try(Box::new(e)), span: self.sp(lo) }
                }
                _ => {
                    let at = self.bump();
                    self.spec_only(ctx, at, "views `e@`");
                    Expr { kind: ExprKind::View(Box::new(e)), span: self.sp(lo) }
                }
            };
        }
    }

    /// `Postfix '[' Expr ']'`, or the subslice `Postfix '[' Expr? '..' Expr? ']'`, which is
    /// legal only as the final projection of a borrowed place.
    fn index_suffix(&mut self, ctx: Ctx, base: Expr, lo: u32) -> PResult<Expr> {
        let at_place = self.subslice_depth == Some(self.depth);
        self.expect_punct(P::LBracket)?;
        let first = if self.is_punct(P::DotDot) { None } else { Some(self.expr(ctx.lifted())?) };
        if self.eat_punct(P::DotDot).is_some() {
            let hi = if self.is_punct(P::RBracket) { None } else { Some(Box::new(self.expr(ctx.lifted())?)) };
            self.expect_punct(P::RBracket)?;
            let span = self.sp(lo);
            if !at_place {
                self.report(
                    codes::MISPLACED_BORROW,
                    span,
                    "a subslice `e[lo..hi]` is only allowed as the borrowed place of `&a[lo..hi]` or \
                     `&mut a[lo..hi]`",
                );
            }
            let kind = ExprKind::Subslice { base: Box::new(base), lo: first.map(Box::new), hi };
            return Ok(Expr { kind, span });
        }
        let Some(index) = first else {
            return Err(self.unexpected("an index"));
        };
        self.expect_punct(P::RBracket)?;
        let kind = ExprKind::Index { base: Box::new(base), index: Box::new(index) };
        Ok(Expr { kind, span: self.sp(lo) })
    }

    /// `Postfix '.' Ident` (a field), `Postfix '.' <built-in> '(' … ')'`, and in 0.2 a tuple
    /// field `Postfix '.' IntLiteral` and a method call `Postfix '.' Ident ( '::' GArgs )?
    /// '(' Args ')'`. `len()` is always the built-in; `update`, `subrange`, `push` and `concat`
    /// are the sequence operations in specification and context-neutral positions and method
    /// calls in executable ones.
    fn dot_suffix(&mut self, ctx: Ctx, base: Expr, lo: u32) -> PResult<Expr> {
        self.expect_punct(P::Dot)?;
        let tok = self.toks[self.pos].clone();
        let name = match &tok.kind {
            T::Ident(name) => name.clone(),
            T::Int(it) => {
                let text = self.text(tok.span);
                let index = match (it.suffix, it.radix) {
                    (None, Radix::Dec) if it.value == text => it.value.parse::<u32>().ok(),
                    _ => None,
                };
                let Some(index) = index else {
                    return Err(self.err(
                        codes::UNEXPECTED_TOKEN,
                        tok.span,
                        "a tuple field is a decimal index without leading zeros, `_` or suffix: `t.0`",
                    ));
                };
                self.bump();
                let kind = ExprKind::TupleField { base: Box::new(base), index, index_span: tok.span };
                return Ok(Expr { kind, span: self.sp(lo) });
            }
            _ => return Err(self.unexpected("a field name, a tuple index or a method name")),
        };
        let name_span = self.bump();
        if name == "await" {
            return Err(self.unsupported(Unsupported::AsyncAwait, name_span));
        }
        let base = Box::new(base);
        let turbofish = self.is_punct(P::ColonColon) && self.is_punct_at(1, P::Lt);
        if !self.is_punct(P::LParen) && !turbofish {
            let field = Ident { name, span: name_span };
            return Ok(Expr { kind: ExprKind::Field { base, field }, span: self.sp(lo) });
        }
        let arity = match name.as_str() {
            _ if turbofish => None,
            "len" => Some(0),
            "push" | "concat" if ctx.mode != Mode::Exec => Some(1),
            "update" | "subrange" if ctx.mode != Mode::Exec => Some(2),
            _ => None,
        };
        let Some(arity) = arity else {
            let generics = if turbofish {
                self.bump();
                let g = self.generic_args()?;
                if !self.is_punct(P::LParen) {
                    return Err(self.unexpected("`(`: type arguments `::<…>` are written on a call"));
                }
                Some(g)
            } else {
                None
            };
            let args = self.call_args(ctx)?;
            let method = Ident { name, span: name_span };
            let call = MethodCall { receiver: base, method, generics, args };
            return Ok(Expr { kind: ExprKind::MethodCall(call), span: self.sp(lo) });
        };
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
            T::Ident(_) | T::Kw(K::SelfType) => return self.path_expr(ctx),
            T::Kw(_) if self.at_builtin_type_path() => return self.path_expr(ctx),
            T::Punct(P::Or | P::OrOr) | T::Kw(K::Move) if !ctx.no_bar => self.closure(ctx)?,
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

    /// `'(' ')'`, `'(' Expr ')'`, or the tuple `'(' Expr ',' Expr ( ',' Expr )* ','? ')'`.
    fn paren_expr(&mut self, ctx: Ctx) -> PResult<ExprKind> {
        let lo = self.expect_punct(P::LParen)?.lo;
        if self.eat_punct(P::RParen).is_some() {
            return Ok(ExprKind::Unit);
        }
        let inner = self.expr(ctx.lifted())?;
        if self.is_punct(P::Comma) {
            let mut elems = vec![inner];
            while self.eat_punct(P::Comma).is_some() {
                if self.is_punct(P::RParen) {
                    break;
                }
                elems.push(self.expr(ctx.lifted())?);
            }
            self.expect_punct(P::RParen)?;
            if elems.len() < 2 {
                return Err(self.err(
                    codes::UNEXPECTED_TOKEN,
                    self.sp(lo),
                    "a tuple has two or more elements; one-element tuples do not exist",
                ));
            }
            return Ok(ExprKind::Tuple(elems));
        }
        self.expect_punct(P::RParen)?;
        Ok(ExprKind::Paren(Box::new(inner)))
    }

    /// `Closure ::= 'move'? '|' ( ClosureParam ( ',' ClosureParam )* )? '|'
    /// ( '->' Type FnClause* Block | Expr )`, `ClosureParam ::= Ident ( ':' Type )?`. The body
    /// is executable; a closure is not a specification expression.
    fn closure(&mut self, ctx: Ctx) -> PResult<ExprKind> {
        let start = self.span();
        let is_move = self.eat_kw(K::Move);
        if ctx.mode == Mode::Spec {
            self.report(codes::EXEC_ONLY_IN_SPEC, start, "closures do not exist in specifications");
        }
        let mut params = Vec::new();
        if self.eat_punct(P::OrOr).is_none() {
            self.expect_punct(P::Or)?;
            if !self.is_punct(P::Or) {
                loop {
                    let plo = self.span().lo;
                    let name = self.ident("a closure parameter name")?;
                    let ty = match self.eat_punct(P::Colon) {
                        Some(_) => Some(self.ty(TyPos::FnParam)?),
                        None => None,
                    };
                    params.push(ClosureParam { name, ty, span: self.sp(plo) });
                    if self.eat_punct(P::Comma).is_none() {
                        break;
                    }
                }
            }
            self.expect_punct(P::Or)?;
        }
        let saved = (self.allow_result, self.in_old, self.allow_self);
        let rest = self.closure_rest(ctx);
        (self.allow_result, self.in_old, self.allow_self) = saved;
        let (ret, clauses, body) = rest?;
        Ok(ExprKind::Closure(Box::new(Closure { is_move, params, ret, clauses, body: Box::new(body) })))
    }

    fn closure_rest(&mut self, ctx: Ctx) -> PResult<(Option<Type>, Vec<Clause>, Expr)> {
        self.in_old = false;
        self.allow_self = false;
        if self.eat_punct(P::Arrow).is_none() {
            self.allow_result = false;
            let body = self.expr(Ctx { mode: Mode::Exec, no_struct: ctx.no_struct, no_bar: ctx.no_bar })?;
            return Ok((None, Vec::new(), body));
        }
        let ret = self.ty(TyPos::Return)?;
        let clauses = self.clauses(ClauseOwner::Closure)?;
        if !self.is_punct(P::LBrace) {
            return Err(self.unexpected("a clause or the `{` of the closure body"));
        }
        self.allow_result = false;
        let lo = self.span().lo;
        let b = self.exec_block(Mode::Exec)?;
        Ok((Some(ret), clauses, Expr { kind: ExprKind::Block(b), span: self.sp(lo) }))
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
                // Accepted only as the whole argument of a call and as the whole initializer of
                // a `const` (see `arg` and `const_item`).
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
                if !self.allow_self && !self.receiver {
                    self.report(
                        codes::MISPLACED_SELF,
                        tok.span,
                        "`self` exists only in the `where` predicate of a refinement type and in a \
                         function, spec function or lemma with a receiver",
                    );
                }
                self.bump();
                ExprKind::SelfValue
            }
            // A closure where a single `|` ends the expression (a binder's upper endpoint).
            T::Punct(P::Or | P::OrOr) | T::Kw(K::Move) => return Err(self.unexpected("an expression")),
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
            T::Kw(k @ (K::Loop | K::For | K::Break | K::Continue)) => {
                return Err(self.err(
                    codes::UNEXPECTED_TOKEN,
                    tok.span,
                    format!("`{}` is a statement, not an expression", k.as_str()),
                ))
            }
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
        if matches!(self.kind(), T::Ident(n) if n == "async")
            && matches!(self.kind_at(1), T::Punct(P::LBrace | P::Or | P::OrOr) | T::Kw(K::Move))
        {
            return Err(self.unsupported(Unsupported::AsyncAwait, self.span()));
        }
        let path = self.path()?;
        let generics = if self.is_punct(P::ColonColon) && self.is_punct_at(1, P::Lt) {
            self.bump();
            let g = self.generic_args()?;
            if !self.is_punct(P::LParen) {
                return Err(self.unexpected("`(`: type arguments `::<…>` are written on a call"));
            }
            Some(Box::new(g))
        } else {
            None
        };
        let kind = if self.is_punct(P::LParen) {
            let args = self.call_args(ctx)?;
            ExprKind::Call(Call { callee: path, generics, args })
        } else if self.is_punct(P::LBrace) && !ctx.no_struct {
            ExprKind::StructLit(self.struct_lit(ctx, path)?)
        } else {
            ExprKind::Path(path)
        };
        Ok(Expr { kind, span: self.sp(lo) })
    }

    /// `'(' ( Arg ( ',' Arg )* ','? )? ')'`.
    fn call_args(&mut self, ctx: Ctx) -> PResult<Vec<Arg>> {
        self.expect_punct(P::LParen)?;
        let mode = if ctx.mode == Mode::Spec { Mode::Spec } else { Mode::Neutral };
        let mut args = Vec::new();
        while !self.is_punct(P::RParen) {
            args.push(self.arg(mode)?);
            if self.eat_punct(P::Comma).is_none() {
                break;
            }
        }
        self.expect_punct(P::RParen)?;
        Ok(args)
    }

    /// `Arg ::= Expr | '&' 'mut'? Expr`, where `Expr` may end in a subslice under a borrow, and
    /// a string literal is accepted as the whole argument (ch. 01 §8.1).
    fn arg(&mut self, mode: Mode) -> PResult<Arg> {
        let lo = self.span().lo;
        if let T::Str(s) = self.kind().clone() {
            if matches!(self.kind_at(1), T::Punct(P::Comma | P::RParen)) {
                let span = self.bump();
                let lit = StrLit { bytes: s.bytes, text: self.text(span) };
                let expr = Expr { kind: ExprKind::Str(lit), span };
                return Ok(Arg { borrow: None, expr, span });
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
        let expr = if borrow.is_some() {
            let e = self.borrow_operand(Ctx::new(mode))?;
            self.check_borrow_place(&e);
            e
        } else {
            self.expr(Ctx::new(mode))?
        };
        Ok(Arg { borrow, expr, span: self.sp(lo) })
    }

    /// `Path '{' ( Ident ':' Expr ( ',' Ident ':' Expr )* ','? )? '}'`, and in 0.2 the
    /// functional update `Path '{' ( Ident ':' Expr ',' )* '..' Expr '}'`.
    fn struct_lit(&mut self, ctx: Ctx, path: Path) -> PResult<StructLit> {
        self.expect_punct(P::LBrace)?;
        let mut fields = Vec::new();
        let mut base = None;
        while !self.is_punct(P::RBrace) {
            if self.eat_punct(P::DotDot).is_some() {
                base = Some(Box::new(self.expr(ctx.lifted())?));
                break;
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
        Ok(StructLit { path, fields, base })
    }

    /// `If ::= 'if' Cond Block ( 'else' ( If | Block ) )?`.
    fn if_expr(&mut self, ctx: Ctx) -> PResult<IfExpr> {
        let lo = self.expect_kw(K::If)?.lo;
        let let_pattern = self.let_condition()?;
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
        Ok(IfExpr { let_pattern, cond: Box::new(cond), then_block, else_branch, span: self.sp(lo) })
    }

    /// `Match ::= 'match' Cond '{' Arm* '}'`, `Arm ::= Pattern '=>' Expr ','?`.
    fn match_expr(&mut self, ctx: Ctx) -> PResult<MatchExpr> {
        self.expect_kw(K::Match)?;
        let scrutinee = self.cond(ctx.mode)?;
        self.expect_punct(P::LBrace)?;
        let mut arms = Vec::new();
        while !self.is_punct(P::RBrace) {
            let lo = self.span().lo;
            let pattern = self.pattern_top(PatPos::Arm)?;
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

    /// `Pattern`, with or-patterns, at the top of an arm, a `let`, or inside another pattern.
    fn pattern_top(&mut self, pos: PatPos) -> PResult<Pattern> {
        self.nested(|p| p.pattern_or(pos))
    }

    /// `Pattern ( '|' Pattern )*`.
    fn pattern_or(&mut self, pos: PatPos) -> PResult<Pattern> {
        let lo = self.span().lo;
        let first = self.pattern_one(pos)?;
        if !self.is_punct(P::Or) {
            return Ok(first);
        }
        let mut alts = vec![first];
        while self.eat_punct(P::Or).is_some() {
            alts.push(self.pattern_one(pos)?);
        }
        Ok(Pattern { kind: PatternKind::Or(alts), span: self.sp(lo) })
    }

    /// One alternative of a pattern (ch. 01 §2 `Pattern`, §8.2).
    fn pattern_one(&mut self, pos: PatPos) -> PResult<Pattern> {
        let lo = self.span().lo;
        let tok = self.toks[self.pos].clone();
        let kind = match tok.kind {
            T::Kw(K::Underscore) => {
                self.bump();
                PatternKind::Wildcard
            }
            T::Kw(K::Mut) => {
                let m = self.bump();
                let name = self.ident("a variable name after `mut`")?;
                if pos == PatPos::Arm {
                    return Err(self.err(
                        codes::BAD_PATTERN,
                        self.sp(lo),
                        "a binding is not a whole match pattern; bind inside one: `Some(mut x)`, \
                         `E::V(mut x)`",
                    ));
                }
                PatternKind::Binding { mutable: Some(m), name }
            }
            T::Kw(K::SomeCtor) => {
                self.bump();
                self.expect_punct(P::LParen)?;
                let binding = match (self.kind().clone(), self.is_punct_at(1, P::RParen)) {
                    (T::Ident(name), true) => SomeBinding::Name(Ident { name, span: self.bump() }),
                    (T::Kw(K::Underscore), true) => SomeBinding::Wildcard(self.bump()),
                    _ => SomeBinding::Pattern(Box::new(self.pattern_top(PatPos::Sub)?)),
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
            T::Punct(P::Minus) | T::Int(_) => {
                let lo_b = self.range_bound()?;
                if self.eat_punct(P::DotDotEq).is_some() {
                    let hi_b = self.range_bound()?;
                    PatternKind::Range { lo: lo_b, hi: hi_b }
                } else {
                    PatternKind::Int { negative: lo_b.negative, lit: lo_b.lit }
                }
            }
            T::Ident(_) | T::Kw(K::SelfType) => {
                let path = self.path()?;
                if self.is_punct(P::LParen) {
                    let elems = self.sub_patterns()?;
                    PatternKind::TupleStruct { path, elems }
                } else if self.is_punct(P::LBrace) {
                    let (fields, rest) = self.field_patterns()?;
                    PatternKind::Struct { path, fields, rest }
                } else {
                    match path.prefix {
                        Some(enum_name) => PatternKind::Variant { enum_name, variant: path.name },
                        None if pos != PatPos::Arm && path.name.name != "Self" => {
                            PatternKind::Binding { mutable: None, name: path.name }
                        }
                        None => {
                            return Err(self.err(
                                codes::BAD_PATTERN,
                                path.span,
                                "a bare name is not a whole match pattern; use `_`, `Some(name)`, \
                                 `Enum::Variant` or bind inside a pattern",
                            ))
                        }
                    }
                }
            }
            T::Punct(P::LParen) => {
                let elems = self.sub_patterns()?;
                if elems.len() < 2 {
                    return Err(self.err(
                        codes::BAD_PATTERN,
                        self.sp(lo),
                        "a tuple pattern has two or more elements",
                    ));
                }
                PatternKind::Tuple(elems)
            }
            _ => return Err(self.unexpected("a pattern")),
        };
        if self.is_punct(P::DotDot) {
            return Err(self.err(
                codes::BAD_PATTERN,
                self.span(),
                "range patterns are inclusive: write `lo..=hi` with integer literals",
            ));
        }
        Ok(Pattern { kind, span: self.sp(lo) })
    }

    /// `'-'? IntLiteral` — a literal pattern or one end of a range pattern.
    fn range_bound(&mut self) -> PResult<RangeBound> {
        let lo = self.span().lo;
        let negative = self.eat_punct(P::Minus).is_some();
        let t = self.toks[self.pos].clone();
        let T::Int(it) = t.kind else {
            return Err(self.unexpected(if negative {
                "an integer literal after `-` in a pattern"
            } else {
                "an integer literal"
            }));
        };
        self.bump();
        let lit = IntLit { value: it.value, radix: it.radix, suffix: it.suffix, text: self.text(t.span) };
        Ok(RangeBound { negative, lit, span: self.sp(lo) })
    }

    /// `'(' ( SubPat ( ',' SubPat )* ','? )? ')'`.
    fn sub_patterns(&mut self) -> PResult<Vec<Pattern>> {
        self.expect_punct(P::LParen)?;
        let mut elems = Vec::new();
        while !self.is_punct(P::RParen) {
            elems.push(self.pattern_top(PatPos::Sub)?);
            if self.eat_punct(P::Comma).is_none() {
                break;
            }
        }
        self.expect_punct(P::RParen)?;
        Ok(elems)
    }

    /// `'{' ( Ident ( ':' SubPat )? ( ',' Ident ( ':' SubPat )? )* ( ',' '..' )? ','? )? '}'`.
    fn field_patterns(&mut self) -> PResult<(Vec<FieldPattern>, bool)> {
        self.expect_punct(P::LBrace)?;
        let mut fields = Vec::new();
        let mut rest = false;
        while !self.is_punct(P::RBrace) {
            if self.eat_punct(P::DotDot).is_some() {
                rest = true;
                self.eat_punct(P::Comma);
                break;
            }
            let lo = self.span().lo;
            let name = self.ident("a field name")?;
            let pattern = match self.eat_punct(P::Colon) {
                Some(_) => Some(self.pattern_top(PatPos::Sub)?),
                None => None,
            };
            fields.push(FieldPattern { name, pattern, span: self.sp(lo) });
            if self.eat_punct(P::Comma).is_none() {
                break;
            }
        }
        self.expect_punct(P::RBrace)?;
        Ok((fields, rest))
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
        let mut binders = Vec::new();
        let mut names = BTreeSet::new();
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
            if !names.insert(self.spelling(name.span)) {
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

/// The doc comment of an item from the `///` lines collected before it.
fn doc_comment(docs: Vec<(Span, String)>) -> Option<DocComment> {
    match (docs.first(), docs.last()) {
        (Some(first), Some(last)) => Some(DocComment {
            span: first.0.to(last.0),
            lines: docs.into_iter().map(|(_, t)| t).collect(),
        }),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
