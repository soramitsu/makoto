//! Misogi — the canonical formatter (`kotowari/05-toolchain.md` §9).
//!
//! One style, no options. The printer walks the syntax tree and, for every token it prints,
//! consumes the next token of the source (as the parser consumed it), so tokens can be
//! neither dropped, added nor reordered; the only token it may add or drop is a trailing
//! comma. Comments are re-emitted in source order between the same two tokens: a comment on
//! the same line as the preceding token stays at the end of that output line, every other
//! comment gets a line of its own. Blank lines between items, statements, match arms, fields
//! and proof steps are preserved (at most one); all other whitespace is decided by the style.
//!
//! Layout is a Wadler-style document of groups that are printed flat when they fit in
//! [`WIDTH`] columns and broken otherwise, with four-space indentation, Rust-like
//! conventions (`} else {`, one clause per line, a body `{` on its own line after clauses,
//! trailing commas in vertical lists) and no other line breaking.
//!
//! Before returning, the result is checked: it must lex to the same tokens (modulo trailing
//! commas, the splitting of `>>`/`>=` that close type arguments, and `||` against `| |` in a
//! closure without parameters), parse to the same tree, and carry the same comments. If not, Misogi refuses with [`codes::FORMATTER_INTERNAL`]
//! rather than produce a changed program.

use crate::ast::*;
use crate::codes;
use crate::debug;
use crate::lexer::{Comment, CommentKind, Token};
use crate::parser;
use makoto_base::{Diagnostic, Diagnostics, FileId, Span};

/// The line width Misogi fills to.
pub const WIDTH: usize = 100;
const INDENT: usize = 4;

pub(crate) fn format_file(file: FileId, source: &str) -> Result<String, Diagnostics> {
    let parsed = parser::parse(file, None, source);
    if parsed.diags.has_errors() {
        return Err(parsed.diags);
    }
    let mut p = Printer::new(source, &parsed.tokens, &parsed.comments);
    p.file(&parsed.file);
    let (doc, error) = p.finish();
    if let Some(msg) = error {
        return Err(internal(file, &msg));
    }
    let out = render(&doc, WIDTH);
    verify(file, source, &parsed, &out)?;
    Ok(out)
}

fn internal(file: FileId, msg: &str) -> Diagnostics {
    let mut d = Diagnostics::new();
    d.push(Diagnostic::error(
        codes::FORMATTER_INTERNAL,
        Span::new(file, 0, 0),
        format!("internal formatter error: {msg}; the file was left unchanged"),
    ));
    d
}

// =============================================================================================
// Consistency check
// =============================================================================================

fn verify(file: FileId, source: &str, parsed: &parser::Parsed, out: &str) -> Result<(), Diagnostics> {
    let re = parser::parse(file, None, out);
    if re.diags.has_errors() {
        return Err(internal(file, "the formatted text does not parse"));
    }
    // The parser's only token rewrite splits type closers. Normalization
    // below performs the same splits, so both token streams are reusable.
    if !token_texts(source, &parsed.tokens).eq(token_texts(out, &re.tokens)) {
        return Err(internal(file, "formatting would change the token sequence"));
    }
    if debug::file_sexp(&parsed.file, false) != debug::file_sexp(&re.file, false) {
        return Err(internal(file, "formatting would change the syntax tree"));
    }
    if comment_texts(source, &parsed.comments) != comment_texts(out, &re.comments) {
        return Err(internal(file, "formatting would change the comments"));
    }
    Ok(())
}

/// Non-trivia token texts with `>>`, `>=`, `>>=` and `||` split into characters and trailing
/// commas (a `,` directly before a closing bracket, `>` included) removed.
fn token_texts<'a>(src: &'a str, toks: &'a [Token]) -> impl Iterator<Item = &'a str> {
    let mut parts = toks.iter().flat_map(|t| {
        let text = &src[t.span.lo as usize..t.span.hi as usize];
        let count = match text {
            "" => 0, // EOF
            ">>" | ">=" | ">>=" | "||" => text.len(),
            _ => 1,
        };
        (0..count).map(move |i| if count == 1 { text } else { &text[i..i + 1] })
    }).peekable();
    std::iter::from_fn(move || loop {
        let part = parts.next()?;
        if part != "," || !matches!(parts.peek(), Some(&")" | &"]" | &"}" | &">")) {
            return Some(part);
        }
    })
}

fn comment_texts(src: &str, comments: &[Comment]) -> Vec<String> {
    comments.iter().map(|c| comment_text(src, c)).collect()
}

/// A comment as Misogi prints it: line comments without trailing whitespace, block comments
/// with LF line endings.
fn comment_text(src: &str, c: &Comment) -> String {
    let raw = &src[c.span.lo as usize..c.span.hi as usize];
    match c.kind {
        CommentKind::Line | CommentKind::Doc => raw.trim_end().to_string(),
        CommentKind::Block => raw.replace("\r\n", "\n"),
    }
}

// =============================================================================================
// Documents and rendering
// =============================================================================================

#[derive(Debug)]
enum Doc {
    Text(String),
    /// A space when the enclosing group is flat, a newline otherwise.
    Line,
    /// Nothing when the enclosing group is flat, a newline otherwise.
    SoftLine,
    /// Always a newline; forces every enclosing group to break.
    HardLine,
    /// A newline and an empty line; forces every enclosing group to break.
    BlankLine,
    /// Text printed only when the enclosing group is broken (trailing commas).
    IfBreak(&'static str),
    /// Text deferred to the end of the current output line (trailing line comments).
    LineSuffix(String),
    /// Contents and whether they contain a forced break.
    Group(Vec<Doc>, bool),
    /// Contents indented by one level when they break.
    Nest(Vec<Doc>),
}

fn render(doc: &Doc, width: usize) -> String {
    let mut out = String::new();
    let mut col = 0usize;
    let mut suffix: Vec<String> = Vec::new();
    let mut stack: Vec<(usize, bool, &Doc)> = vec![(0, false, doc)];
    while let Some((ind, flat, d)) = stack.pop() {
        match d {
            Doc::Text(s) => {
                out.push_str(s);
                col = match s.rfind('\n') {
                    Some(i) => s[i + 1..].chars().count(),
                    None => col + s.chars().count(),
                };
            }
            Doc::Line if flat => {
                out.push(' ');
                col += 1;
            }
            Doc::SoftLine if flat => {}
            Doc::Line | Doc::SoftLine | Doc::HardLine => newline(&mut out, &mut col, &mut suffix, ind, false),
            Doc::BlankLine => newline(&mut out, &mut col, &mut suffix, ind, true),
            Doc::IfBreak(s) => {
                if !flat {
                    out.push_str(s);
                    col += s.len();
                }
            }
            Doc::LineSuffix(s) => suffix.push(s.clone()),
            Doc::Group(items, forced) => {
                let f = flat || (!*forced && fits(items, &stack, width.saturating_sub(col)));
                for it in items.iter().rev() {
                    stack.push((ind, f, it));
                }
            }
            Doc::Nest(items) => {
                for it in items.iter().rev() {
                    stack.push((ind + INDENT, flat, it));
                }
            }
        }
    }
    for s in suffix.drain(..) {
        out.push_str(&s);
    }
    let len = out.trim_end().len();
    out.truncate(len);
    if !out.is_empty() {
        out.push('\n');
    }
    out
}

/// End the current line (flushing deferred comments and trailing blanks) and indent the next.
/// Consecutive newlines collapse: at most one empty line, and none at the start.
fn newline(out: &mut String, col: &mut usize, suffix: &mut Vec<String>, ind: usize, blank: bool) {
    for s in suffix.drain(..) {
        out.push_str(&s);
    }
    while out.ends_with(' ') || out.ends_with('\t') {
        out.pop();
    }
    if out.is_empty() {
        *col = 0;
        return;
    }
    let have = out.len() - out.trim_end_matches('\n').len();
    let want = if blank { 2 } else { 1 };
    for _ in have..want {
        out.push('\n');
    }
    out.push_str(&" ".repeat(ind));
    *col = ind;
}

/// Whether `items`, printed flat, followed by the rest of the document up to its next
/// possible line break, fits in `width` columns.
fn fits(items: &[Doc], rest: &[(usize, bool, &Doc)], width: usize) -> bool {
    let mut remaining = width as isize;
    let mut cmds: Vec<(bool, &Doc)> = items.iter().rev().map(|d| (true, d)).collect();
    let mut rest_idx = rest.len();
    loop {
        if remaining < 0 {
            return false;
        }
        let (flat, d) = match cmds.pop() {
            Some(c) => c,
            None => {
                if rest_idx == 0 {
                    return true;
                }
                rest_idx -= 1;
                (rest[rest_idx].1, rest[rest_idx].2)
            }
        };
        match d {
            Doc::Text(s) => match s.find('\n') {
                Some(i) => return remaining >= s[..i].chars().count() as isize,
                None => remaining -= s.chars().count() as isize,
            },
            Doc::Line if flat => remaining -= 1,
            Doc::SoftLine if flat => {}
            Doc::Line | Doc::SoftLine | Doc::HardLine | Doc::BlankLine => return true,
            Doc::IfBreak(s) => {
                if !flat {
                    remaining -= s.len() as isize;
                }
            }
            Doc::LineSuffix(_) => {}
            Doc::Group(items, forced) => {
                let f = flat && !*forced;
                for it in items.iter().rev() {
                    cmds.push((f, it));
                }
            }
            Doc::Nest(items) => {
                for it in items.iter().rev() {
                    cmds.push((flat, it));
                }
            }
        }
    }
}

// =============================================================================================
// The printer
// =============================================================================================

struct Frame {
    group: bool,
    items: Vec<Doc>,
    forced: bool,
}

struct Printer<'a> {
    src: &'a str,
    toks: &'a [Token],
    comments: &'a [Comment],
    /// Comments are emitted strictly in order; this is the first one not yet emitted.
    next_comment: usize,
    /// The next source token to print.
    pos: usize,
    /// Source offset of the end of the last printed token or comment.
    cursor: u32,
    stack: Vec<Frame>,
    /// The last pushed element is visible text (not a space or a line break).
    last_is_text: bool,
    /// An inline block comment was just printed: the next token needs a space before it.
    pending_space: bool,
    /// The next token starts a list element (item, statement, arm, field, step): blank lines
    /// before it and its comments are preserved.
    at_boundary: bool,
    error: Option<String>,
}

impl<'a> Printer<'a> {
    fn new(src: &'a str, toks: &'a [Token], comments: &'a [Comment]) -> Self {
        Printer {
            src,
            toks,
            comments,
            next_comment: 0,
            pos: 0,
            cursor: 0,
            stack: vec![Frame { group: false, items: Vec::new(), forced: false }],
            last_is_text: false,
            pending_space: false,
            at_boundary: true,
            error: None,
        }
    }

    fn finish(mut self) -> (Doc, Option<String>) {
        if self.stack.len() != 1 {
            self.fail("unbalanced layout groups".to_string());
        }
        let root = self.stack.swap_remove(0);
        // A forced group: printed in break mode, without indentation.
        (Doc::Group(root.items, true), self.error)
    }

    fn fail(&mut self, msg: String) {
        if self.error.is_none() {
            self.error = Some(msg);
        }
    }

    // ---- document building ----------------------------------------------------------------

    fn push(&mut self, d: Doc) {
        let forcing = match &d {
            Doc::HardLine | Doc::BlankLine => true,
            Doc::Text(s) => s.contains('\n'),
            _ => false,
        };
        if forcing {
            for f in &mut self.stack {
                f.forced = true;
            }
        }
        match &d {
            Doc::Text(s) => {
                self.last_is_text = s != " ";
                self.pending_space = false;
            }
            Doc::Line | Doc::SoftLine | Doc::HardLine | Doc::BlankLine => {
                self.last_is_text = false;
                self.pending_space = false;
            }
            _ => {}
        }
        self.stack.last_mut().expect("root frame").items.push(d);
    }

    fn open_group(&mut self) {
        self.stack.push(Frame { group: true, items: Vec::new(), forced: false });
    }

    /// Open a group that starts at the next source token. Comments on their own lines before
    /// that token are printed first, outside the group, so they do not force it to break.
    fn open_group_at_token(&mut self) {
        self.leading_comments(true);
        self.open_group();
    }

    fn open_nest(&mut self) {
        self.stack.push(Frame { group: false, items: Vec::new(), forced: false });
    }

    fn close(&mut self) {
        if self.stack.len() < 2 {
            self.fail("closed the root frame".to_string());
            return;
        }
        let f = self.stack.pop().expect("checked");
        let d = if f.group { Doc::Group(f.items, f.forced) } else { Doc::Nest(f.items) };
        self.stack.last_mut().expect("checked").items.push(d);
    }

    fn space(&mut self) {
        self.push(Doc::Text(" ".to_string()));
    }

    fn line(&mut self) {
        self.push(Doc::Line);
    }

    fn softline(&mut self) {
        self.push(Doc::SoftLine);
    }

    fn hardline(&mut self) {
        self.push(Doc::HardLine);
    }

    /// Text that is not a source token: only an added trailing comma.
    fn added_comma(&mut self) {
        self.push(Doc::Text(",".to_string()));
    }

    // ---- tokens and comments --------------------------------------------------------------

    fn eof_index(&self) -> usize {
        self.toks.len() - 1
    }

    fn token_text(&self, i: usize) -> &'a str {
        let s = self.toks[i].span;
        &self.src[s.lo as usize..s.hi as usize]
    }

    /// Index of the first comment at or after the start of token `pos`.
    fn gap_end(&self) -> usize {
        let lo = self.toks[self.pos].span.lo;
        self.comments.partition_point(|c| c.span.lo < lo)
    }

    fn has_pending_comments(&self) -> bool {
        self.next_comment < self.gap_end()
    }

    fn blank_between(&self, a: u32, b: u32) -> bool {
        self.src.get(a as usize..b as usize).is_some_and(|s| s.matches('\n').count() >= 2)
    }

    /// Whether the next source token is `text`.
    fn at(&self, text: &str) -> bool {
        self.pos < self.eof_index() && self.token_text(self.pos) == text
    }

    /// Print the next source token, which must be `expected`, with the comments before and
    /// on the same line after it.
    fn tok(&mut self, expected: &str) {
        self.leading_comments(true);
        if self.pos >= self.eof_index() {
            self.fail(format!("expected `{expected}` but the source has no more tokens"));
            return;
        }
        let text = self.token_text(self.pos);
        if text != expected {
            self.fail(format!("expected `{expected}`, the source has `{text}`"));
        }
        if self.pending_space && self.last_is_text && !matches!(text, "," | ";" | ")" | "]" | "." | ":") {
            self.space();
        }
        self.push(Doc::Text(text.to_string()));
        self.cursor = self.toks[self.pos].span.hi;
        self.pos += 1;
        self.at_boundary = false;
        self.trailing_comments();
    }

    /// Consume a trailing comma of the source that the layout prints only when broken.
    fn skip_comma(&mut self) {
        self.leading_comments(true);
        if self.token_text(self.pos) != "," {
            self.fail("expected a trailing comma".to_string());
            return;
        }
        self.cursor = self.toks[self.pos].span.hi;
        self.pos += 1;
        self.trailing_comments();
    }

    /// Comments after the token just printed and on its line: a line comment is deferred to
    /// the end of the output line, a block comment stays inline.
    fn trailing_comments(&mut self) {
        let end = self.gap_end();
        while self.next_comment < end {
            let c = &self.comments[self.next_comment];
            if self.src[self.cursor as usize..c.span.lo as usize].contains('\n') {
                break;
            }
            let text = comment_text(self.src, c);
            let (kind, hi) = (c.kind, c.span.hi);
            self.next_comment += 1;
            self.cursor = hi;
            match kind {
                CommentKind::Line | CommentKind::Doc => {
                    self.push(Doc::LineSuffix(format!(" {text}")));
                    break;
                }
                CommentKind::Block => {
                    let after_opener = self.pos > 0 && matches!(self.token_text(self.pos - 1), "(" | "[");
                    if !after_opener {
                        self.space();
                    }
                    self.push(Doc::Text(text));
                    self.pending_space = true;
                }
            }
        }
    }

    /// Comments before the next token that are on lines of their own, each printed on its own
    /// line. `before_token`: a line break (blank at a boundary, if the source had one) follows
    /// the last comment; otherwise the caller decides what follows.
    fn leading_comments(&mut self, before_token: bool) {
        let end = self.gap_end();
        let mut emitted = 0;
        while self.next_comment < end {
            let c = &self.comments[self.next_comment];
            let (lo, hi) = (c.span.lo, c.span.hi);
            let text = comment_text(self.src, c);
            let blank = (self.at_boundary || emitted > 0) && self.blank_between(self.cursor, lo);
            self.push(if blank { Doc::BlankLine } else { Doc::HardLine });
            self.push(Doc::Text(text));
            self.cursor = hi;
            self.next_comment += 1;
            emitted += 1;
        }
        if emitted > 0 && before_token {
            let next = self.toks[self.pos].span.lo;
            let blank = self.at_boundary && self.blank_between(self.cursor, next);
            self.push(if blank { Doc::BlankLine } else { Doc::HardLine });
        }
    }

    /// Comments before a closing bracket (or the end of the file), printed inside the
    /// enclosing indentation; the caller prints the line break after them. `after_element`:
    /// the container is not empty, so a blank line before the first comment is preserved.
    fn dangling_comments(&mut self, after_element: bool) {
        if !self.has_pending_comments() {
            return;
        }
        self.at_boundary = after_element;
        self.leading_comments(false);
        self.at_boundary = false;
    }

    /// A break between two list elements, blank if the source had an empty line there.
    fn boundary(&mut self) {
        let next = if self.has_pending_comments() {
            self.comments[self.next_comment].span.lo
        } else {
            self.toks[self.pos].span.lo
        };
        let blank = self.blank_between(self.cursor, next);
        self.push(if blank { Doc::BlankLine } else { Doc::HardLine });
        self.at_boundary = true;
    }

    /// A delimited, comma-separated list: flat when it fits, else one element per line with a
    /// trailing comma (when `trailing` commas are legal).
    fn list<T>(&mut self, open: &str, close: &str, items: &[T], trailing: bool, mut f: impl FnMut(&mut Self, &T)) {
        self.tok(open);
        if items.is_empty() {
            if self.has_pending_comments() {
                self.open_nest();
                self.dangling_comments(false);
                self.close();
                self.hardline();
            }
            self.tok(close);
            return;
        }
        self.open_group();
        self.open_nest();
        self.softline();
        for (i, x) in items.iter().enumerate() {
            if i > 0 {
                self.tok(",");
                self.line();
            }
            f(self, x);
        }
        if trailing {
            self.push(Doc::IfBreak(","));
            if self.at(",") {
                self.skip_comma();
            }
        }
        self.dangling_comments(true);
        self.close();
        self.softline();
        self.close();
        self.tok(close);
    }

    /// The comma after an element of an always-broken list (fields, variants, arms).
    fn vertical_comma(&mut self, last: bool) {
        if !last || self.at(",") {
            self.tok(",");
        } else {
            self.added_comma();
        }
    }

    // ---- items ----------------------------------------------------------------------------

    fn file(&mut self, f: &File) {
        for (i, item) in f.items.iter().enumerate() {
            if i > 0 {
                self.boundary();
            }
            self.item(item);
        }
        self.dangling_comments(!f.items.is_empty());
        if self.pos != self.eof_index() {
            let rest = self.token_text(self.pos);
            self.fail(format!("token `{rest}` was not printed"));
        }
    }

    fn item(&mut self, it: &Item) {
        for a in &it.attrs {
            self.tok("#");
            self.tok("[");
            self.tok(&a.name.name);
            if !a.cases.is_empty() {
                self.list("(", ")", &a.cases, false, |p, x| p.tok(&x.text));
            }
            if !a.args.is_empty() {
                self.list("(", ")", &a.args, false, |p, x| p.tok(&x.name));
            }
            self.tok("]");
            self.hardline();
        }
        if it.vis.is_pub() {
            self.tok("pub");
            self.space();
        }
        match &it.kind {
            ItemKind::Fn(f) => {
                if f.constant.is_some() {
                    self.tok("const");
                    self.space();
                }
                if f.partial.is_some() {
                    self.tok("partial");
                    self.space();
                }
                self.tok("fn");
                self.space();
                self.signature(&f.name, &f.generics, &f.self_param, &f.params, f.ret.as_ref());
                self.clauses(&f.clauses);
                match &f.body {
                    Some(b) => {
                        self.before_body(&f.clauses);
                        self.body_block(b);
                    }
                    None => self.tok(";"),
                }
            }
            ItemKind::SpecFn(f) => {
                self.tok("spec");
                self.space();
                self.tok("fn");
                self.space();
                self.signature(&f.name, &f.generics, &f.self_param, &f.params, Some(&f.ret));
                self.clauses(&f.clauses);
                match f.body.as_ref().map(|b| &b.expr.kind) {
                    Some(ExprKind::Block(b)) => {
                        self.before_body(&f.clauses);
                        self.body_block(b);
                    }
                    Some(_) => self.fail("spec fn body is not a block".to_string()),
                    None => self.tok(";"),
                }
            }
            ItemKind::Lemma(l) => {
                self.tok("lemma");
                self.space();
                self.signature(&l.name, &l.generics, &l.self_param, &l.params, None);
                self.clauses(&l.clauses);
                match &l.body {
                    Some(b) => {
                        self.before_body(&l.clauses);
                        self.proof_block(b);
                    }
                    None => self.tok(";"),
                }
            }
            ItemKind::Axiom(a) => {
                self.tok("axiom");
                self.space();
                self.signature(&a.name, &a.generics, &None, &a.params, None);
                self.clauses(&a.clauses);
                self.tok(";");
            }
            ItemKind::Struct(s) => {
                self.tok("struct");
                self.space();
                self.tok(&s.name.name);
                self.generics(&s.generics);
                if let Some(ts) = &s.tuple {
                    self.list("(", ")", ts, true, |p, t| p.ty(t));
                    self.tok(";");
                    return;
                }
                self.space();
                self.vertical(&s.fields, |p, f, last| {
                    p.field_decl(f);
                    p.vertical_comma(last);
                });
                if let Some(inv) = &s.invariant {
                    self.space();
                    self.open_group();
                    self.tok("invariant");
                    self.space();
                    self.tok("|");
                    self.tok(&inv.binder.name);
                    self.tok("|");
                    self.open_nest();
                    self.line();
                    self.expr(&inv.pred.expr);
                    self.close();
                    self.close();
                }
            }
            ItemKind::Enum(e) => {
                self.tok("enum");
                self.space();
                self.tok(&e.name.name);
                self.generics(&e.generics);
                self.space();
                self.vertical(&e.variants, |p, v, last| {
                    p.tok(&v.name.name);
                    match &v.fields {
                        VariantFields::Unit => {}
                        VariantFields::Tuple(ts) => p.list("(", ")", ts, true, |p, t| p.ty(t)),
                        VariantFields::Named(fs) => {
                            p.space();
                            p.brace_list(fs, false, |p, f| p.field_decl(f), |_| {});
                        }
                    }
                    p.vertical_comma(last);
                });
            }
            ItemKind::TypeAlias(t) => {
                self.tok("type");
                self.space();
                self.tok(&t.name.name);
                self.generics(&t.generics);
                self.space();
                self.tok("=");
                self.space();
                self.ty(&t.ty);
                if let Some(r) = &t.refinement {
                    self.space();
                    self.tok("where");
                    self.space();
                    self.expr(&r.expr);
                }
                self.clauses(&t.clauses);
                self.tok(";");
            }
            ItemKind::Trait(t) => {
                self.tok("trait");
                self.space();
                self.tok(&t.name.name);
                self.generics(&t.generics);
                if !t.bounds.is_empty() {
                    self.tok(":");
                    self.space();
                    self.bounds(&t.bounds);
                }
                self.space();
                self.vertical(&t.items, |p, it, _| p.item(it));
            }
            ItemKind::Impl(i) => {
                self.tok("impl");
                self.generics(&i.generics);
                self.space();
                if let Some(tr) = &i.trait_ref {
                    self.trait_ref(tr);
                    self.space();
                    self.tok("for");
                    self.space();
                }
                self.ty(&i.self_ty);
                self.space();
                self.vertical(&i.items, |p, it, _| p.item(it));
            }
            ItemKind::Const(c) => {
                self.tok("const");
                self.space();
                self.tok(&c.name.name);
                self.tok(":");
                self.space();
                self.ty(&c.ty);
                self.space();
                self.tok("=");
                self.space();
                self.expr(&c.value);
                self.tok(";");
            }
            ItemKind::Example(e) => {
                self.tok("example");
                self.space();
                self.path(&e.callee);
                self.list("(", ")", &e.args, true, |p, a| {
                    p.expr(&a.before.expr);
                    if let Some(after) = &a.after {
                        p.space();
                        p.tok("=>");
                        p.space();
                        p.expr(&after.expr);
                    }
                });
                if let Some(o) = &e.outcome {
                    self.space();
                    self.tok(o.cmp.spelling());
                    self.space();
                    self.expr(&o.value.expr);
                }
                self.tok(";");
            }
            ItemKind::Use(u) => {
                self.tok("use");
                self.space();
                self.path_prefix(&u.module);
                match &u.names {
                    UseNames::One(name) => self.tok(&name.name),
                    // Keep a note on an imported name beside that name, even
                    // when the whole group would otherwise fit on one line.
                    UseNames::Group { names, span } if self.comments.get(self.next_comment).is_some_and(|c| c.span.lo < span.hi) => {
                        self.vertical(names, |p, n, last| {
                            p.tok(&n.name);
                            p.vertical_comma(last);
                        });
                    }
                    UseNames::Group { names, .. } => self.list("{", "}", names, true, |p, n| p.tok(&n.name)),
                }
                self.tok(";");
            }
            ItemKind::Mod(m) => {
                self.tok("mod");
                self.space();
                self.tok(&m.name.name);
                self.tok(";");
            }
        }
    }

    /// `{` elements one per line `}`; `{}` when empty.
    fn vertical<T>(&mut self, items: &[T], mut f: impl FnMut(&mut Self, &T, bool)) {
        self.tok("{");
        if items.is_empty() && !self.has_pending_comments() {
            self.tok("}");
            return;
        }
        self.open_nest();
        for (i, x) in items.iter().enumerate() {
            if i == 0 {
                self.hardline();
            } else {
                self.boundary();
            }
            f(self, x, i + 1 == items.len());
        }
        self.dangling_comments(!items.is_empty());
        self.close();
        self.hardline();
        self.tok("}");
    }

    fn field_decl(&mut self, f: &FieldDecl) {
        if f.vis.is_pub() {
            self.tok("pub");
            self.space();
        }
        self.tok(&f.name.name);
        self.tok(":");
        self.space();
        self.ty(&f.ty);
    }

    /// `{ a, b, tail }` flat when it fits, else one element per line with a trailing comma
    /// after the last element (none after the `tail`, a struct literal's `..base` or a
    /// pattern's `..`, which prints itself); `{}` when empty.
    fn brace_list<T>(
        &mut self,
        items: &[T],
        has_tail: bool,
        mut f: impl FnMut(&mut Self, &T),
        tail: impl FnOnce(&mut Self),
    ) {
        self.tok("{");
        if items.is_empty() && !has_tail && !self.has_pending_comments() {
            self.tok("}");
            return;
        }
        self.open_group();
        self.open_nest();
        self.line();
        for (i, x) in items.iter().enumerate() {
            if i > 0 {
                self.tok(",");
                self.line();
            }
            f(self, x);
        }
        if has_tail {
            if !items.is_empty() {
                self.tok(",");
                self.line();
            }
            tail(self);
        } else if !items.is_empty() {
            self.push(Doc::IfBreak(","));
            if self.at(",") {
                self.skip_comma();
            }
        }
        self.dangling_comments(!items.is_empty() || has_tail);
        self.close();
        self.line();
        self.close();
        self.tok("}");
    }

    fn generics(&mut self, g: &Option<Generics>) {
        let Some(g) = g else { return };
        self.list("<", ">", &g.params, true, |p, gp| match &gp.kind {
            GenericParamKind::Type { name, bounds } => {
                p.tok(&name.name);
                if !bounds.is_empty() {
                    p.tok(":");
                    p.space();
                    p.bounds(bounds);
                }
            }
            GenericParamKind::Const { name } => {
                p.tok("const");
                p.space();
                p.tok(&name.name);
                p.tok(":");
                p.space();
                p.tok("usize");
            }
        });
    }

    fn bounds(&mut self, bs: &[Bound]) {
        for (i, b) in bs.iter().enumerate() {
            if i > 0 {
                self.space();
                self.tok("+");
                self.space();
            }
            match &b.kind {
                BoundKind::Trait(tr) => self.trait_ref(tr),
                BoundKind::Fn { kind, params, ret } => {
                    self.tok(kind.as_str());
                    self.list("(", ")", params, false, |p, t| p.ty(t));
                    if let Some(r) = ret {
                        self.space();
                        self.tok("->");
                        self.space();
                        self.ty(r);
                    }
                }
            }
        }
    }

    fn trait_ref(&mut self, tr: &TraitRef) {
        self.path(&tr.path);
        if let Some(a) = &tr.args {
            self.generic_args(a);
        }
    }

    fn generic_args(&mut self, a: &GenericArgs) {
        self.list("<", ">", &a.args, true, |p, x| match x {
            GenericArg::Type(t) => p.ty(t),
            GenericArg::Const(e) => p.expr(e),
        });
    }

    fn self_param(&mut self, s: &SelfParam) {
        match s.kind {
            SelfKind::Value => {}
            SelfKind::Ref => self.tok("&"),
            SelfKind::RefMut => {
                self.tok("&");
                self.tok("mut");
                self.space();
            }
        }
        self.tok("self");
    }

    fn signature(
        &mut self,
        name: &Ident,
        generics: &Option<Generics>,
        self_param: &Option<SelfParam>,
        params: &[Param],
        ret: Option<&Type>,
    ) {
        enum P<'x> {
            Receiver(&'x SelfParam),
            Param(&'x Param),
        }
        self.tok(&name.name);
        self.generics(generics);
        let all: Vec<P> = self_param.iter().map(P::Receiver).chain(params.iter().map(P::Param)).collect();
        self.list("(", ")", &all, true, |p, x| match x {
            P::Receiver(s) => p.self_param(s),
            P::Param(x) => {
                if x.ghost.is_some() {
                    p.tok("ghost");
                    p.space();
                }
                p.tok(&x.name.name);
                p.tok(":");
                p.space();
                p.ty(&x.ty);
            }
        });
        if let Some(r) = ret {
            self.space();
            self.tok("->");
            self.space();
            self.ty(r);
        }
    }

    fn before_body(&mut self, clauses: &[Clause]) {
        if clauses.is_empty() {
            self.space();
        } else {
            self.hardline();
        }
    }

    fn clauses(&mut self, cs: &[Clause]) {
        if cs.is_empty() {
            return;
        }
        self.open_nest();
        for c in cs {
            self.hardline();
            self.tok(c.kind.keyword());
            self.space();
            match &c.kind {
                ClauseKind::Requires(e) | ClauseKind::Ensures(e) | ClauseKind::Invariant(e) => {
                    self.expr(&e.expr)
                }
                ClauseKind::Decreases(es) => {
                    for (i, e) in es.iter().enumerate() {
                        if i > 0 {
                            self.tok(",");
                            self.space();
                        }
                        self.expr(&e.expr);
                    }
                }
                ClauseKind::Uses(ids) => {
                    for (i, e) in ids.iter().enumerate() {
                        if i > 0 {
                            self.tok(",");
                            self.space();
                        }
                        self.tok(&e.name);
                    }
                }
                ClauseKind::Writes { buf, lo, hi } => {
                    // Like a subslice: `writes out[a..b]`.
                    self.tok(&buf.name);
                    self.tok("[");
                    self.expr(&lo.expr);
                    self.tok("..");
                    self.expr(&hi.expr);
                    self.tok("]");
                }
            }
        }
        self.close();
    }

    fn path_prefix(&mut self, prefix: &Ident) {
        for segment in prefix.name.split("::") {
            self.tok(segment);
            self.tok("::");
        }
    }

    fn path(&mut self, p: &Path) {
        if let Some(m) = &p.prefix {
            self.path_prefix(m);
        }
        self.tok(&p.name.name);
    }

    fn ty(&mut self, t: &Type) {
        match &t.kind {
            TypeKind::Bool => self.tok("bool"),
            TypeKind::Int(i) => self.tok(i.as_str()),
            TypeKind::Unit => {
                self.tok("(");
                self.tok(")");
            }
            TypeKind::MathInt => self.tok("int"),
            TypeKind::Nat => self.tok("nat"),
            TypeKind::Path(p) => self.path(p),
            TypeKind::Array { elem, len } => {
                self.tok("[");
                self.ty(elem);
                self.tok(";");
                self.space();
                self.expr(len);
                self.tok("]");
            }
            TypeKind::Ref { mutable, referent } => {
                self.tok("&");
                if *mutable {
                    self.tok("mut");
                    self.space();
                }
                self.ty(referent);
            }
            TypeKind::SliceRef { mutable, elem } => {
                self.tok("&");
                if *mutable {
                    self.tok("mut");
                    self.space();
                }
                self.tok("[");
                self.ty(elem);
                self.tok("]");
            }
            TypeKind::Option(x) | TypeKind::Seq(x) => {
                self.tok(if matches!(t.kind, TypeKind::Option(_)) { "Option" } else { "Seq" });
                self.tok("<");
                self.ty(x);
                self.tok(">");
            }
            TypeKind::Tuple(xs) => self.list("(", ")", xs, true, |p, x| p.ty(x)),
            TypeKind::Instance { path, args } => {
                self.path(path);
                self.generic_args(args);
            }
            TypeKind::Fn(f) => {
                if f.partial.is_some() {
                    self.tok("partial");
                    self.space();
                }
                self.tok("fn");
                self.list("(", ")", &f.params, true, |p, x| {
                    if let Some(n) = &x.name {
                        p.tok(&n.name);
                        p.tok(":");
                        p.space();
                    }
                    p.ty(&x.ty);
                });
                if let Some(r) = &f.ret {
                    self.space();
                    self.tok("->");
                    self.space();
                    self.ty(r);
                }
            }
            TypeKind::SelfType => self.tok("Self"),
            TypeKind::Str => self.tok("str"),
        }
    }

    fn label_def(&mut self, l: &Option<Label>) {
        if let Some(l) = l {
            self.tok(&format!("'{}", l.name));
            self.tok(":");
            self.space();
        }
    }

    /// `let Pattern =` of `if let` and `while let`.
    fn let_condition(&mut self, p: Option<&Pattern>) {
        if let Some(p) = p {
            self.tok("let");
            self.space();
            self.pattern(p);
            self.space();
            self.tok("=");
            self.space();
        }
    }

    fn args(&mut self, args: &[Arg]) {
        self.list("(", ")", args, true, |p, a| {
            match a.borrow {
                Some(BorrowKind::Shared) => p.tok("&"),
                Some(BorrowKind::Mut) => {
                    p.tok("&");
                    p.tok("mut");
                    p.space();
                }
                None => {}
            }
            p.expr(&a.expr);
        });
    }

    // ---- blocks and statements ------------------------------------------------------------

    fn block_contents(&mut self, b: &Block) {
        let mut first = true;
        for s in &b.stmts {
            if first {
                self.hardline();
            } else {
                self.boundary();
            }
            first = false;
            self.stmt(s);
        }
        if let Some(t) = &b.tail {
            if first {
                self.hardline();
            } else {
                self.boundary();
            }
            first = false;
            self.expr(t);
        }
        self.dangling_comments(!first);
    }

    /// A function, loop or proof-level body: always one statement per line.
    fn body_block(&mut self, b: &Block) {
        self.tok("{");
        if b.stmts.is_empty() && b.tail.is_none() && !self.has_pending_comments() {
            self.tok("}");
            return;
        }
        self.open_nest();
        self.block_contents(b);
        self.close();
        self.hardline();
        self.tok("}");
    }

    /// A block inside an expression, laid out by the enclosing group: `{ tail }` on one line
    /// when it has no statements and fits.
    fn inline_block(&mut self, b: &Block) {
        self.tok("{");
        if b.stmts.is_empty() && b.tail.is_none() && !self.has_pending_comments() {
            self.tok("}");
            return;
        }
        self.open_nest();
        if b.stmts.is_empty() {
            if let Some(t) = &b.tail {
                self.line();
                self.expr(t);
                self.dangling_comments(true);
            } else {
                self.dangling_comments(false);
            }
        } else {
            self.block_contents(b);
        }
        self.close();
        self.line();
        self.tok("}");
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Let(l) => {
                self.tok("let");
                self.space();
                if l.mutable.is_some() {
                    self.tok("mut");
                    self.space();
                }
                self.binding(&l.name, l.ty.as_ref());
                self.expr(&l.init);
                self.tok(";");
            }
            StmtKind::GhostLet(g) => {
                self.tok("ghost");
                self.space();
                self.tok("let");
                self.space();
                self.binding(&g.name, g.ty.as_ref());
                self.expr(&g.init.expr);
                self.tok(";");
            }
            StmtKind::Assign(a) => {
                self.expr(&a.place);
                self.space();
                self.tok(a.op.as_str());
                self.space();
                self.expr(&a.value);
                self.tok(";");
            }
            StmtKind::Expr(e) => {
                self.expr(&e.expr);
                if e.semi {
                    self.tok(";");
                }
            }
            StmtKind::While(w) => {
                if w.unroll {
                    self.tok("#");
                    self.tok("[");
                    self.tok("unroll");
                    self.tok("]");
                    self.hardline();
                }
                self.label_def(&w.label);
                self.tok("while");
                self.space();
                self.let_condition(w.let_pattern.as_deref());
                self.expr(&w.cond);
                self.clauses(&w.clauses);
                self.before_body(&w.clauses);
                self.body_block(&w.body);
            }
            StmtKind::Loop(l) => {
                self.label_def(&l.label);
                self.tok("loop");
                self.clauses(&l.clauses);
                self.before_body(&l.clauses);
                self.body_block(&l.body);
            }
            StmtKind::For(f) => {
                self.label_def(&f.label);
                self.tok("for");
                self.space();
                match &f.pat.kind {
                    ForPatKind::Name(n) => self.tok(&n.name),
                    ForPatKind::Tuple(ns) => self.list("(", ")", ns, false, |p, n| p.tok(&n.name)),
                    ForPatKind::Wildcard => self.tok("_"),
                }
                self.space();
                self.tok("in");
                self.space();
                match &f.iter {
                    ForIter::Range { lo, hi, inclusive } => {
                        self.expr(lo);
                        self.tok(if *inclusive { "..=" } else { ".." });
                        self.expr(hi);
                    }
                    ForIter::Borrow { kind, place, .. } => {
                        self.tok("&");
                        if *kind == BorrowKind::Mut {
                            self.tok("mut");
                            self.space();
                        }
                        self.expr(place);
                    }
                    ForIter::Expr(x) => self.expr(x),
                }
                self.clauses(&f.clauses);
                self.before_body(&f.clauses);
                self.body_block(&f.body);
            }
            StmtKind::Break(l) | StmtKind::Continue(l) => {
                self.tok(if matches!(s.kind, StmtKind::Break(_)) { "break" } else { "continue" });
                if let Some(l) = l {
                    self.space();
                    self.tok(&format!("'{}", l.name));
                }
                self.tok(";");
            }
            StmtKind::LetPattern(l) => {
                self.tok("let");
                self.space();
                self.pattern(&l.pattern);
                if let Some(t) = &l.ty {
                    self.tok(":");
                    self.space();
                    self.ty(t);
                }
                self.space();
                self.tok("=");
                self.space();
                self.expr(&l.init);
                if let Some(b) = &l.else_block {
                    self.space();
                    self.tok("else");
                    self.space();
                    self.body_block(b);
                }
                self.tok(";");
            }
            StmtKind::Return(v) => {
                self.tok("return");
                if let Some(e) = v {
                    self.space();
                    self.expr(e);
                }
                self.tok(";");
            }
            StmtKind::Assert(a) => self.assert(a),
            StmtKind::Assume(e) => {
                self.tok("assume");
                self.space();
                self.expr(&e.expr);
                self.tok(";");
            }
            StmtKind::Proof(b) => {
                self.tok("proof");
                self.space();
                self.proof_block(b);
            }
        }
    }

    /// `name (: T)? = ` of a binding.
    fn binding(&mut self, name: &Ident, ty: Option<&Type>) {
        self.tok(&name.name);
        if let Some(t) = ty {
            self.tok(":");
            self.space();
            self.ty(t);
        }
        self.space();
        self.tok("=");
        self.space();
    }

    fn assert(&mut self, a: &AssertStmt) {
        self.tok("assert");
        self.space();
        self.expr(&a.expr.expr);
        if let Some(h) = &a.hint {
            self.space();
            self.tok("by");
            self.space();
            match &h.kind {
                HintKind::Auto => self.tok("auto"),
                HintKind::Arith => self.tok("arith"),
                HintKind::Bits => self.tok("bits"),
                HintKind::Compute => self.tok("compute"),
                HintKind::Unfold(ps) => {
                    self.tok("unfold");
                    self.list("(", ")", ps, false, |p, x| p.path(x));
                }
                HintKind::Block(b) => self.proof_block(b),
            }
        }
        self.tok(";");
    }

    fn proof_block(&mut self, b: &ProofBlock) {
        self.tok("{");
        if b.steps.is_empty() && !self.has_pending_comments() {
            self.tok("}");
            return;
        }
        self.open_nest();
        for (i, s) in b.steps.iter().enumerate() {
            if i == 0 {
                self.hardline();
            } else {
                self.boundary();
            }
            self.proof_step(s);
        }
        self.dangling_comments(!b.steps.is_empty());
        self.close();
        self.hardline();
        self.tok("}");
    }

    fn proof_step(&mut self, s: &ProofStep) {
        match &s.kind {
            ProofStepKind::Assert(a) => self.assert(a),
            ProofStepKind::Assume(e) => {
                self.tok("assume");
                self.space();
                self.expr(&e.expr);
                self.tok(";");
            }
            ProofStepKind::Let(l) => {
                self.tok("let");
                self.space();
                self.binding(&l.name, l.ty.as_ref());
                self.expr(&l.init.expr);
                self.tok(";");
            }
            ProofStepKind::Call(c) => {
                self.path(&c.callee);
                self.list("(", ")", &c.args, true, |p, a| p.expr(&a.expr));
                self.tok(";");
            }
            ProofStepKind::If(i) => self.proof_if(i),
            ProofStepKind::Match(m) => {
                self.tok("match");
                self.space();
                self.expr(&m.scrutinee.expr);
                self.space();
                self.tok("{");
                if m.arms.is_empty() && !self.has_pending_comments() {
                    self.tok("}");
                    return;
                }
                self.open_nest();
                for (i, a) in m.arms.iter().enumerate() {
                    if i == 0 {
                        self.hardline();
                    } else {
                        self.boundary();
                    }
                    self.pattern(&a.pattern);
                    self.space();
                    self.tok("=>");
                    self.space();
                    self.proof_block(&a.body);
                    if a.comma {
                        self.tok(",");
                    }
                }
                self.dangling_comments(!m.arms.is_empty());
                self.close();
                self.hardline();
                self.tok("}");
            }
        }
    }

    fn proof_if(&mut self, i: &ProofIf) {
        self.tok("if");
        self.space();
        self.expr(&i.cond.expr);
        self.space();
        self.proof_block(&i.then_block);
        match &i.else_branch {
            Some(ProofElse::If(e)) => {
                self.space();
                self.tok("else");
                self.space();
                self.proof_if(e);
            }
            Some(ProofElse::Block(b)) => {
                self.space();
                self.tok("else");
                self.space();
                self.proof_block(b);
            }
            None => {}
        }
    }

    // ---- expressions ----------------------------------------------------------------------

    fn pattern(&mut self, p: &Pattern) {
        match &p.kind {
            PatternKind::Wildcard => self.tok("_"),
            PatternKind::OptionSome(b) => {
                self.tok("Some");
                self.tok("(");
                match b {
                    SomeBinding::Name(n) => self.tok(&n.name),
                    SomeBinding::Wildcard(_) => self.tok("_"),
                    SomeBinding::Pattern(x) => self.pattern(x),
                }
                self.tok(")");
            }
            PatternKind::OptionNone => self.tok("None"),
            PatternKind::Variant { enum_name, variant } => {
                self.path_prefix(enum_name);
                self.tok(&variant.name);
            }
            PatternKind::Int { negative, lit } => {
                if *negative {
                    self.tok("-");
                }
                self.tok(&lit.text);
            }
            PatternKind::Bool(b) => self.tok(if *b { "true" } else { "false" }),
            PatternKind::Binding { mutable, name } => {
                if mutable.is_some() {
                    self.tok("mut");
                    self.space();
                }
                self.tok(&name.name);
            }
            PatternKind::TupleStruct { path, elems } => {
                self.path(path);
                self.list("(", ")", elems, true, |p, x| p.pattern(x));
            }
            PatternKind::Struct { path, fields, rest } => {
                self.path(path);
                self.space();
                self.brace_list(
                    fields,
                    *rest,
                    |p, f| {
                        p.tok(&f.name.name);
                        if let Some(x) = &f.pattern {
                            p.tok(":");
                            p.space();
                            p.pattern(x);
                        }
                    },
                    |p| {
                        p.tok("..");
                        if p.at(",") {
                            p.skip_comma();
                        }
                    },
                );
            }
            PatternKind::Tuple(xs) => self.list("(", ")", xs, true, |p, x| p.pattern(x)),
            PatternKind::Or(xs) => {
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        self.space();
                        self.tok("|");
                        self.space();
                    }
                    self.pattern(x);
                }
            }
            PatternKind::Range { lo, hi } => {
                for (i, b) in [lo, hi].into_iter().enumerate() {
                    if i > 0 {
                        self.tok("..=");
                    }
                    if b.negative {
                        self.tok("-");
                    }
                    self.tok(&b.lit.text);
                }
            }
        }
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Int(l) => self.tok(&l.text),
            ExprKind::Bool(b) => self.tok(if *b { "true" } else { "false" }),
            ExprKind::Str(s) | ExprKind::ByteString(s) => self.tok(&s.text),
            ExprKind::Unit => {
                self.tok("(");
                self.tok(")");
            }
            ExprKind::Path(p) => self.path(p),
            ExprKind::Call(c) => {
                self.path(&c.callee);
                if let Some(g) = &c.generics {
                    self.tok("::");
                    self.generic_args(g);
                }
                self.args(&c.args);
            }
            ExprKind::IntBound { ty, bound } => {
                self.tok(ty.as_str());
                self.tok("::");
                self.tok(bound.as_str());
            }
            ExprKind::Paren(x) => {
                self.tok("(");
                self.expr(x);
                self.tok(")");
            }
            ExprKind::Array(xs) => self.list("[", "]", xs, true, |p, x| p.expr(x)),
            ExprKind::Repeat { elem, len } => {
                self.tok("[");
                self.expr(elem);
                self.tok(";");
                self.space();
                self.expr(len);
                self.tok("]");
            }
            ExprKind::StructLit(s) => {
                self.path(&s.path);
                self.space();
                self.brace_list(
                    &s.fields,
                    s.base.is_some(),
                    |p, f| {
                        p.tok(&f.name.name);
                        p.tok(":");
                        p.space();
                        p.expr(&f.value);
                    },
                    |p| {
                        p.tok("..");
                        if let Some(b) = &s.base {
                            p.expr(b);
                        }
                    },
                );
            }
            ExprKind::OptionSome(x) => {
                self.tok("Some");
                self.tok("(");
                self.expr(x);
                self.tok(")");
            }
            ExprKind::OptionNone => self.tok("None"),
            ExprKind::If(i) => {
                self.open_group_at_token();
                self.if_chain(i);
                self.close();
            }
            ExprKind::Match(m) => self.match_expr(m),
            ExprKind::Block(b) => {
                self.open_group_at_token();
                self.inline_block(b);
                self.close();
            }
            ExprKind::Unreachable => self.tok("unreachable"),
            ExprKind::Old(x) => {
                self.tok("old");
                self.tok("(");
                self.expr(x);
                self.tok(")");
            }
            ExprKind::Result => self.tok("result"),
            ExprKind::SelfValue => self.tok("self"),
            ExprKind::SeqEmpty => {
                self.tok("Seq");
                self.tok("::");
                self.tok("empty");
                self.tok("(");
                self.tok(")");
            }
            ExprKind::Field { base, field } => {
                self.expr(base);
                self.tok(".");
                self.tok(&field.name);
            }
            ExprKind::Index { base, index } => {
                self.expr(base);
                self.tok("[");
                self.expr(index);
                self.tok("]");
            }
            ExprKind::Len(base) => {
                self.expr(base);
                self.tok(".");
                self.tok("len");
                self.tok("(");
                self.tok(")");
            }
            ExprKind::SeqUpdate { base, index, value } => self.builtin(base, "update", &[index, value]),
            ExprKind::SeqSubrange { base, lo, hi } => self.builtin(base, "subrange", &[lo, hi]),
            ExprKind::SeqPush { base, value } => self.builtin(base, "push", &[value]),
            ExprKind::SeqConcat { base, other } => self.builtin(base, "concat", &[other]),
            ExprKind::Unary { op, operand, .. } => {
                self.tok(op.as_str());
                self.expr(operand);
            }
            ExprKind::Binary { .. } | ExprKind::Chain { .. } => self.operator_chain(e),
            ExprKind::Cast { expr, kind, ty, .. } => {
                self.expr(expr);
                self.space();
                self.tok(kind.as_str());
                self.space();
                self.ty(ty);
            }
            ExprKind::Quant(q) => {
                self.open_group_at_token();
                self.tok(q.kind.as_str());
                self.space();
                self.tok("|");
                for (i, b) in q.binders.iter().enumerate() {
                    if i > 0 {
                        self.tok(",");
                        self.space();
                    }
                    self.tok(&b.name.name);
                    match &b.kind {
                        BinderKind::Typed(t) => {
                            self.tok(":");
                            self.space();
                            self.ty(t);
                        }
                        BinderKind::Range { lo, hi } => {
                            self.space();
                            self.tok("in");
                            self.space();
                            self.expr(lo);
                            self.tok("..");
                            self.expr(hi);
                        }
                    }
                }
                self.tok("|");
                self.open_nest();
                self.line();
                self.expr(&q.body);
                self.close();
                self.close();
            }
            ExprKind::Tuple(xs) => self.list("(", ")", xs, true, |p, x| p.expr(x)),
            ExprKind::TupleField { base, index, .. } => {
                self.expr(base);
                self.tok(".");
                self.tok(&index.to_string());
            }
            ExprKind::MethodCall(m) => {
                self.expr(&m.receiver);
                self.tok(".");
                self.tok(&m.method.name);
                if let Some(g) = &m.generics {
                    self.tok("::");
                    self.generic_args(g);
                }
                self.args(&m.args);
            }
            ExprKind::Try(x) => {
                self.expr(x);
                self.tok("?");
            }
            ExprKind::Closure(c) => self.closure(c),
            ExprKind::Deref(x) => {
                self.tok("*");
                self.expr(x);
            }
            ExprKind::View(x) => {
                self.expr(x);
                self.tok("@");
            }
            ExprKind::Subslice { base, lo, hi } => {
                self.expr(base);
                self.tok("[");
                if let Some(x) = lo {
                    self.expr(x);
                }
                self.tok("..");
                if let Some(x) = hi {
                    self.expr(x);
                }
                self.tok("]");
            }
        }
    }

    fn closure(&mut self, c: &Closure) {
        if c.is_move.is_some() {
            self.tok("move");
            self.space();
        }
        if c.params.is_empty() {
            if self.at("||") {
                self.tok("||");
            } else {
                self.tok("|");
                self.tok("|");
            }
        } else {
            self.tok("|");
            for (i, x) in c.params.iter().enumerate() {
                if i > 0 {
                    self.tok(",");
                    self.space();
                }
                self.tok(&x.name.name);
                if let Some(t) = &x.ty {
                    self.tok(":");
                    self.space();
                    self.ty(t);
                }
            }
            self.tok("|");
        }
        match (&c.ret, &c.body.kind) {
            (Some(r), ExprKind::Block(b)) => {
                self.space();
                self.tok("->");
                self.space();
                self.ty(r);
                self.clauses(&c.clauses);
                self.before_body(&c.clauses);
                self.body_block(b);
            }
            (Some(_), _) => self.fail("closure body after `->` is not a block".to_string()),
            (None, _) => {
                self.space();
                self.expr(&c.body);
            }
        }
    }

    fn builtin(&mut self, base: &Expr, name: &str, args: &[&Box<Expr>]) {
        self.expr(base);
        self.tok(".");
        self.tok(name);
        self.list("(", ")", args, false, |p, a| p.expr(a));
    }

    fn if_chain(&mut self, i: &IfExpr) {
        self.tok("if");
        self.space();
        self.let_condition(i.let_pattern.as_deref());
        self.expr(&i.cond);
        self.space();
        self.inline_block(&i.then_block);
        match &i.else_branch {
            Some(Else::If(e)) => {
                self.space();
                self.tok("else");
                self.space();
                self.if_chain(e);
            }
            Some(Else::Block(b)) => {
                self.space();
                self.tok("else");
                self.space();
                self.inline_block(b);
            }
            None => {}
        }
    }

    fn match_expr(&mut self, m: &MatchExpr) {
        self.tok("match");
        self.space();
        self.expr(&m.scrutinee);
        self.space();
        self.tok("{");
        if m.arms.is_empty() && !self.has_pending_comments() {
            self.tok("}");
            return;
        }
        self.open_nest();
        for (i, a) in m.arms.iter().enumerate() {
            if i == 0 {
                self.hardline();
            } else {
                self.boundary();
            }
            self.pattern(&a.pattern);
            self.space();
            self.tok("=>");
            self.space();
            if let ExprKind::Block(b) = &a.body.kind {
                self.open_group_at_token();
                self.inline_block(b);
                self.close();
                if a.comma {
                    self.tok(",");
                }
            } else {
                self.expr(&a.body);
                self.vertical_comma(i + 1 == m.arms.len());
            }
        }
        self.dangling_comments(!m.arms.is_empty());
        self.close();
        self.hardline();
        self.tok("}");
    }

    /// A run of binary operators of one precedence level (or a comparison chain), broken
    /// before the operators when it does not fit.
    fn operator_chain(&mut self, e: &Expr) {
        let mut operands: Vec<&Expr> = Vec::new();
        let mut ops: Vec<&'static str> = Vec::new();
        match &e.kind {
            ExprKind::Chain { first, rest } => {
                operands.push(first);
                for l in rest {
                    ops.push(l.op.as_str());
                    operands.push(&l.operand);
                }
            }
            ExprKind::Binary { op, .. } => flatten(e, op.level(), &mut operands, &mut ops),
            _ => operands.push(e),
        }
        self.open_group_at_token();
        self.expr(operands[0]);
        self.open_nest();
        for (op, rhs) in ops.iter().zip(&operands[1..]) {
            self.line();
            self.tok(op);
            self.space();
            self.expr(rhs);
        }
        self.close();
        self.close();
    }
}

/// Collect the operands and operators of a run of binary operators of precedence `level`, in
/// source order.
fn flatten<'e>(e: &'e Expr, level: u8, operands: &mut Vec<&'e Expr>, ops: &mut Vec<&'static str>) {
    if let ExprKind::Binary { op, lhs, rhs, .. } = &e.kind {
        if op.level() == level {
            match op {
                // Right-associative.
                BinaryOp::Implies => {
                    operands.push(lhs);
                    ops.push(op.as_str());
                    flatten(rhs, level, operands, ops);
                }
                // Non-associative.
                BinaryOp::Iff
                | BinaryOp::Eq
                | BinaryOp::Ne
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge => {
                    operands.push(lhs);
                    ops.push(op.as_str());
                    operands.push(rhs);
                }
                _ => {
                    flatten(lhs, level, operands, ops);
                    ops.push(op.as_str());
                    operands.push(rhs);
                }
            }
            return;
        }
    }
    operands.push(e);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer;

    #[test]
    fn normalization_agrees_on_raw_tokens_and_split_type_closers() {
        let file = FileId(1);
        for source in [
            "fn f() { let a: Option<u8>=None; let b: Option<Option<u8>>=Some(a); }",
            "fn f(x: Option<Option<u8>>) { y >>= 2; assert y >= 0 || y >> 1 == 0; }",
            r#"fn f() { g("é", b">>=", [1, 2,],); }"#,
        ] {
            let parsed = parser::parse(file, None, source);
            assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
            let raw = lexer::lex(file, source);
            assert!(token_texts(source, &parsed.tokens).eq(token_texts(source, &raw.tokens)));
        }
        let text = r#"a,>>=x || b,>=y, "é", b">>=","#;
        let tokens = lexer::lex(file, text).tokens;
        assert!(token_texts(text, &tokens).eq([
            "a", ">", ">", "=", "x", "|", "|", "b", ">", "=", "y", ",", "\"é\"", ",", "b\">>=\"", ",",
        ]));
    }

    #[test]
    fn the_consistency_check_refuses_changed_programs() {
        let src = "fn f() { g(a, b); }\n";
        let parsed = parser::parse(FileId(0), None, src);
        assert!(verify(FileId(0), src, &parsed, "fn f() {\n    g(a, b);\n}\n").is_ok());
        // Trailing commas and the split of `>>` are the only token differences allowed.
        assert!(verify(FileId(0), src, &parsed, "fn f() {\n    g(a, b,);\n}\n").is_ok());
        for wrong in ["fn f() { g(b, a); }\n", "fn f() { g(a, b) }\n", "fn f() { g(a, b); } // new\n", "fn f( {"] {
            let d = verify(FileId(0), src, &parsed, wrong).unwrap_err();
            assert_eq!(d.iter().next().unwrap().code, codes::FORMATTER_INTERNAL, "{wrong}");
        }
        let a = lexer::lex(FileId(0), "x: Seq<Seq<int>>= e").tokens;
        let b = lexer::lex(FileId(0), "x: Seq<Seq<int> > = e").tokens;
        assert!(token_texts("x: Seq<Seq<int>>= e", &a).eq(token_texts("x: Seq<Seq<int> > = e", &b)));
    }

    #[test]
    fn rendering_collapses_newlines_and_trims() {
        let doc = Doc::Group(
            vec![
                Doc::Text("a  ".to_string()),
                Doc::HardLine,
                Doc::HardLine,
                Doc::BlankLine,
                Doc::BlankLine,
                Doc::Text("b".to_string()),
                Doc::LineSuffix(" // c".to_string()),
                Doc::Text(";".to_string()),
            ],
            true,
        );
        assert_eq!(render(&doc, WIDTH), "a\n\nb; // c\n");
    }
}

#[cfg(test)]
mod format_tests;
