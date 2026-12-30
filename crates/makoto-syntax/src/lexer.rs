//! The lexer (`kotowari/01-language.md` §1).
//!
//! [`lex`] turns a source text into tokens and comments. It never fails: every lexical error
//! is a diagnostic, and a malformed token becomes a [`TokenKind::Error`] token (already
//! diagnosed) so that the parser can recover without cascading messages. The token list
//! always ends with exactly one [`TokenKind::Eof`].

use crate::ast::{IntSuffix, IntType, Radix};
use crate::codes::{self, Unsupported};
use makoto_base::{Diagnostic, Diagnostics, FileId, Span};

/// A token: its kind and its byte span. The source text of a token is `&src[lo..hi]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    /// An identifier that is not a reserved word (contextual words included).
    Ident(String),
    /// A reserved word (ch. 01 §1), including the type and constructor names and `_`.
    Kw(Kw),
    /// A well-formed integer literal.
    Int(IntToken),
    /// `'ident` in a label position (ch. 01 §8.1): after `break` or `continue`, or before `:`
    /// at the start of a statement. Every other `'ident` is a lifetime, reported (`E0227`) and
    /// lexed as [`TokenKind::Error`]. Holds the name without the quote.
    Label(String),
    /// A well-formed string literal.
    Str(StrToken),
    /// A fixed byte array literal, including its contiguous `b` prefix.
    ByteString(StrToken),
    Punct(Punct),
    /// A malformed or unsupported token; its diagnostic has already been reported.
    Error,
    Eof,
}

/// A well-formed integer literal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntToken {
    /// Decimal value without leading zeros.
    pub value: String,
    pub radix: Radix,
    pub suffix: Option<IntSuffix>,
}

/// A well-formed string literal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StrToken {
    pub bytes: Vec<u8>,
}

macro_rules! keywords {
    ($($name:ident = $text:literal,)*) => {
        /// Reserved words (ch. 01 §1). They are never identifiers.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum Kw { $($name,)* }

        impl Kw {
            pub fn lookup(s: &str) -> Option<Kw> {
                match s { $($text => Some(Kw::$name),)* _ => None }
            }

            pub fn as_str(self) -> &'static str {
                match self { $(Kw::$name => $text,)* }
            }
        }
    };
}

keywords! {
    As = "as", Assert = "assert", Assume = "assume", Axiom = "axiom", By = "by",
    Const = "const", Decreases = "decreases", Else = "else", Ensures = "ensures",
    Enum = "enum", Example = "example", Exists = "exists", False = "false", Fn = "fn",
    Forall = "forall", Ghost = "ghost", If = "if", In = "in", Invariant = "invariant",
    Lemma = "lemma", Let = "let", Match = "match", Mod = "mod", Mut = "mut", Old = "old",
    Proof = "proof", Pub = "pub", Requires = "requires", Result = "result",
    Return = "return", SelfValue = "self", Spec = "spec", Struct = "struct", True = "true",
    Type = "type", Unreachable = "unreachable", Use = "use", Uses = "uses",
    Where = "where", While = "while",
    Bool = "bool", I8 = "i8", I16 = "i16", I32 = "i32", I64 = "i64", U8 = "u8",
    U16 = "u16", U32 = "u32", U64 = "u64", Usize = "usize", Int = "int", Nat = "nat",
    OptionTy = "Option", SeqTy = "Seq", SomeCtor = "Some", NoneCtor = "None",
    Underscore = "_",
    Break = "break", Continue = "continue", Extern = "extern", For = "for", Impl = "impl",
    Loop = "loop", Partial = "partial", Trait = "trait", Trusted = "trusted",
    Move = "move", SelfType = "Self",
    Isize = "isize", I128 = "i128", U128 = "u128", Char = "char", Str = "str",
    F32 = "f32", F64 = "f64",
}

impl Kw {
    /// The machine integer type named by this keyword, if any.
    pub fn int_type(self) -> Option<IntType> {
        IntType::lookup(self.as_str())
    }
}

macro_rules! puncts {
    ($($first:literal => [$($name:ident = $text:literal),+],)+) => {
        /// Punctuation tokens (ch. 01 §1), plus the `as%` cast token.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum Punct { $($($name,)+)+ AsWrap }

        impl Punct {
            pub fn as_str(self) -> &'static str {
                match self { $($(Self::$name => $text,)+)+ Self::AsWrap => "as%" }
            }

            fn prefix(rest: &str) -> Option<Self> {
                match *rest.as_bytes().first()? {
                    $($first => {
                        $(if rest.starts_with($text) { return Some(Self::$name); })+
                        None
                    })+
                    _ => None,
                }
            }

            #[cfg(test)]
            const SYMBOLS: &'static [Self] = &[$($(Self::$name,)+)+];
        }
    };
}

// Longest match within each leading byte. The word lexer handles `as%`.
puncts! {
    b'<' => [Iff = "<==>", ShlAssign = "<<=", ShlWrap = "<<%", Shl = "<<", Le = "<=", Lt = "<"],
    b'>' => [ShrAssign = ">>=", Shr = ">>", Ge = ">=", Gt = ">"],
    b'=' => [Implies = "==>", EqEq = "==", FatArrow = "=>", Eq = "="],
    b'+' => [PlusWrap = "+%", PlusAssign = "+=", Plus = "+"],
    b'-' => [MinusWrap = "-%", MinusAssign = "-=", Arrow = "->", Minus = "-"],
    b'*' => [StarWrap = "*%", StarAssign = "*=", Star = "*"],
    b'/' => [SlashAssign = "/=", Slash = "/"],
    b'%' => [PercentAssign = "%=", Percent = "%"],
    b'&' => [AndAnd = "&&", AndAssign = "&=", And = "&"],
    b'|' => [OrOr = "||", OrAssign = "|=", Or = "|"],
    b'^' => [CaretAssign = "^=", Caret = "^"],
    b'!' => [Ne = "!=", Bang = "!"],
    b'.' => [DotDotEq = "..=", DotDot = "..", Dot = "."],
    b':' => [ColonColon = "::", Colon = ":"],
    b',' => [Comma = ","],
    b';' => [Semi = ";"],
    b'(' => [LParen = "("],
    b')' => [RParen = ")"],
    b'[' => [LBracket = "["],
    b']' => [RBracket = "]"],
    b'{' => [LBrace = "{"],
    b'}' => [RBrace = "}"],
    b'#' => [Hash = "#"],
    b'?' => [Question = "?"],
    b'@' => [At = "@"],
}

/// A comment. Its text is `&src[lo..hi]`; a line comment's span excludes the line ending.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Comment {
    pub kind: CommentKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommentKind {
    /// `// …` (but not `///`).
    Line,
    /// `/// …`: a doc comment, recognised before `//`.
    Doc,
    /// `/* … */`, nesting.
    Block,
}

/// The output of [`lex`].
#[derive(Clone, Debug)]
pub struct Lexed {
    /// Ends with exactly one [`TokenKind::Eof`] whose span is empty at the end of the text.
    pub tokens: Vec<Token>,
    /// In source order.
    pub comments: Vec<Comment>,
    pub diags: Diagnostics,
}

/// Lex a whole source text.
pub fn lex(file: FileId, src: &str) -> Lexed {
    let mut lx = Lexer {
        src,
        b: src.as_bytes(),
        pos: 0,
        file,
        first_quote: None,
        out: Lexed { tokens: Vec::new(), comments: Vec::new(), diags: Diagnostics::new() },
    };
    lx.prescan();
    lx.run();
    lx.classify_quotes();
    lx.out
}

struct Lexer<'s> {
    src: &'s str,
    b: &'s [u8],
    pos: usize,
    file: FileId,
    first_quote: Option<usize>,
    out: Lexed,
}

impl<'s> Lexer<'s> {
    fn span(&self, lo: usize, hi: usize) -> Span {
        Span::new(self.file, lo as u32, hi as u32)
    }

    fn byte(&self, ahead: usize) -> Option<u8> {
        self.b.get(self.pos + ahead).copied()
    }

    fn push(&mut self, kind: TokenKind, lo: usize, hi: usize) {
        let span = self.span(lo, hi);
        self.out.tokens.push(Token { kind, span });
    }

    fn error(&mut self, code: &str, lo: usize, hi: usize, msg: impl Into<String>) {
        let span = self.span(lo, hi);
        self.out.diags.error(code, span, msg);
    }

    fn unsupported(&mut self, u: Unsupported, lo: usize, hi: usize) {
        self.error(u.code(), lo, hi, crate::profile::refusal(u));
    }

    /// NUL bytes and bare carriage returns are errors wherever they occur, comments and
    /// string literals included (ch. 01 §1).
    fn prescan(&mut self) {
        if !self.src.contains('\0') && !self.src.contains('\r') {
            return;
        }
        for i in 0..self.b.len() {
            match self.b[i] {
                0 => self.error(codes::NUL_BYTE, i, i + 1, "NUL byte in source"),
                b'\r' if self.b.get(i + 1) != Some(&b'\n') => self.error(
                    codes::BARE_CR,
                    i,
                    i + 1,
                    "carriage return not followed by a line feed",
                ),
                _ => {}
            }
        }
    }

    fn run(&mut self) {
        if self.src.starts_with('\u{FEFF}') {
            self.error(codes::BYTE_ORDER_MARK, 0, 3, "byte-order mark at the start of the file");
            self.pos = 3;
        }
        loop {
            // Whitespace: ASCII space, tab, LF, CRLF. Bare CR and NUL were reported above.
            while matches!(self.byte(0), Some(b' ' | b'\t' | b'\n' | b'\r' | 0)) {
                self.pos += 1;
            }
            let Some(c) = self.byte(0) else {
                let end = self.b.len();
                self.push(TokenKind::Eof, end, end);
                return;
            };
            match c {
                b'/' if self.byte(1) == Some(b'/') => self.line_comment(),
                b'/' if self.byte(1) == Some(b'*') => self.block_comment(),
                b'b' if self.byte(1) == Some(b'"') => self.string(true),
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => self.word(),
                b'0'..=b'9' => self.number(),
                b'"' => self.string(false),
                b'\'' => self.quote(),
                0x80.. => self.non_ascii(),
                _ => self.punct(),
            }
        }
    }

    fn eat_word_chars(&mut self) {
        while matches!(self.byte(0), Some(b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_')) {
            self.pos += 1;
        }
    }

    fn line_comment(&mut self) {
        let start = self.pos;
        let kind = if self.src[start..].starts_with("///") { CommentKind::Doc } else { CommentKind::Line };
        let end = self.src[start..].find('\n').map_or(self.b.len(), |i| start + i);
        let text_end = if end > start && self.b[end - 1] == b'\r' { end - 1 } else { end };
        let span = self.span(start, text_end);
        self.out.comments.push(Comment { kind, span });
        self.pos = end;
    }

    fn block_comment(&mut self) {
        let start = self.pos;
        self.pos += 2;
        let mut depth = 1usize;
        while self.pos < self.b.len() {
            match (self.b[self.pos], self.byte(1)) {
                (b'/', Some(b'*')) => {
                    depth += 1;
                    self.pos += 2;
                }
                (b'*', Some(b'/')) => {
                    depth -= 1;
                    self.pos += 2;
                    if depth == 0 {
                        break;
                    }
                }
                _ => self.pos += 1,
            }
        }
        if depth > 0 {
            self.pos = self.b.len();
            self.error(
                codes::UNTERMINATED_BLOCK_COMMENT,
                start,
                start + 2,
                "unterminated block comment",
            );
        }
        let span = self.span(start, self.pos);
        self.out.comments.push(Comment { kind: CommentKind::Block, span });
    }

    fn word(&mut self) {
        let start = self.pos;
        self.eat_word_chars();
        let text = &self.src[start..self.pos];
        if text == "as" && self.byte(0) == Some(b'%') {
            self.pos += 1;
            self.push(TokenKind::Punct(Punct::AsWrap), start, self.pos);
        } else if let Some(k) = Kw::lookup(text) {
            self.push(TokenKind::Kw(k), start, self.pos);
        } else {
            self.push(TokenKind::Ident(text.to_string()), start, self.pos);
        }
    }

    fn number(&mut self) {
        let src = self.src;
        let start = self.pos;
        self.eat_word_chars();
        let run = &src[start..self.pos];
        // `1.5`, `1.5e-3`: a decimal run followed by `.` and a digit is a float literal, except
        // right after a `.`: `t.0.1` is two tuple field accesses (ch. 01 §8.2 `Postfix`).
        let after_dot = matches!(self.out.tokens.last(), Some(Token { kind: TokenKind::Punct(Punct::Dot), .. }));
        if !after_dot
            && self.byte(0) == Some(b'.')
            && self.byte(1).is_some_and(|b| b.is_ascii_digit())
            && run.bytes().all(|b| b.is_ascii_digit() || b == b'_')
        {
            self.pos += 1;
            self.eat_word_chars();
            if matches!(self.byte(0), Some(b'+' | b'-'))
                && src[start..self.pos].ends_with(['e', 'E'])
                && self.byte(1).is_some_and(|b| b.is_ascii_digit())
            {
                self.pos += 1;
                self.eat_word_chars();
            }
            self.unsupported(Unsupported::FloatingPoint, start, self.pos);
            self.push(TokenKind::Error, start, self.pos);
            return;
        }
        match parse_int_literal(run) {
            Ok(tok) => self.push(TokenKind::Int(tok), start, self.pos),
            Err(IntError::Malformed(why)) => {
                self.error(
                    codes::MALFORMED_INT,
                    start,
                    self.pos,
                    format!("malformed integer literal `{run}`: {why}"),
                );
                self.push(TokenKind::Error, start, self.pos);
            }
            Err(IntError::Unsupported(u)) => {
                self.unsupported(u, start, self.pos);
                self.push(TokenKind::Error, start, self.pos);
            }
        }
    }

    fn string(&mut self, byte_array: bool) {
        const MAX_BYTES: usize = 65535;
        let start = self.pos;
        self.pos += if byte_array { 2 } else { 1 };
        let opening_end = self.pos;
        let mut bytes = Vec::new();
        // One excess byte suffices to diagnose an oversized byte array. Keep
        // scanning to preserve escape errors, termination and the token span.
        let limit = if byte_array { MAX_BYTES + 1 } else { usize::MAX };
        let mut append = |raw: &[u8]| {
            let n = raw.len().min(limit - bytes.len());
            bytes.extend_from_slice(&raw[..n]);
        };
        let mut bad_escape: Option<(usize, usize)> = None;
        loop {
            let Some(c) = self.byte(0) else {
                self.error(codes::UNTERMINATED_STRING, start, opening_end, "unterminated string literal");
                self.push(TokenKind::Error, start, self.b.len());
                return;
            };
            match c {
                b'"' => {
                    self.pos += 1;
                    break;
                }
                b'\\' => {
                    let esc = self.pos;
                    let simple = match self.byte(1) {
                        Some(b'n') => Some(b'\n'),
                        Some(b'r') => Some(b'\r'),
                        Some(b't') => Some(b'\t'),
                        Some(b'\\') => Some(b'\\'),
                        Some(b'"') => Some(b'"'),
                        Some(b'0') => Some(0),
                        _ => None,
                    };
                    if let Some(v) = simple {
                        append(&[v]);
                        self.pos += 2;
                    } else if self.byte(1) == Some(b'x') {
                        let hex = |b: Option<u8>| b.and_then(|b| (b as char).to_digit(16));
                        match (hex(self.byte(2)), hex(self.byte(3))) {
                            (Some(h), Some(l)) => {
                                append(&[(h * 16 + l) as u8]);
                                self.pos += 4;
                            }
                            _ => {
                                bad_escape.get_or_insert((esc, esc + 2));
                                self.pos += 2;
                            }
                        }
                    } else {
                        // Skip the backslash and the character after it (if any, and if it is
                        // not the end of the text).
                        let next_len = self.src[esc + 1..].chars().next().map_or(0, char::len_utf8);
                        bad_escape.get_or_insert((esc, esc + 1 + next_len));
                        self.pos += 1 + next_len;
                    }
                }
                _ => {
                    // Both delimiters are ASCII, so a run ends on a UTF-8 boundary.
                    let rest = &self.b[self.pos..];
                    let n = rest.iter().position(|&b| matches!(b, b'"' | b'\\')).unwrap_or(rest.len());
                    append(&rest[..n]);
                    self.pos += n;
                }
            }
        }
        if let Some((lo, hi)) = bad_escape {
            let d = Diagnostic::error(
                codes::MALFORMED_ESCAPE,
                self.span(start, opening_end),
                "malformed escape in string literal",
            )
            .with_label(self.span(lo, hi), "expected one of \\n \\r \\t \\\\ \\\" \\0 \\xHH");
            self.out.diags.push(d);
            self.push(TokenKind::Error, start, self.pos);
        } else if byte_array && bytes.len() > MAX_BYTES {
            self.error(codes::BYTE_STRING_TOO_LONG, start, self.pos, "a byte string may contain at most 65535 decoded bytes");
            self.push(TokenKind::Error, start, self.pos);
        } else {
            let literal = StrToken { bytes };
            let kind = if byte_array { TokenKind::ByteString(literal) } else { TokenKind::Str(literal) };
            self.push(kind, start, self.pos);
        }
    }

    /// `'x'` (a character literal, outside the profile) or `'a` (a label or a lifetime, told
    /// apart by [`Lexer::classify_quotes`]).
    fn quote(&mut self) {
        let start = self.pos;
        let rest = &self.src[start + 1..];
        let mut chars = rest.chars();
        match (chars.next(), chars.next()) {
            (Some('\\'), Some(c)) => {
                self.pos = start + 2 + c.len_utf8();
                if self.byte(0) == Some(b'\'') {
                    self.pos += 1;
                }
                self.unsupported(Unsupported::CharType, start, self.pos);
            }
            (Some(c), Some('\'')) if c != '\n' => {
                self.pos = start + 1 + c.len_utf8() + 1;
                self.unsupported(Unsupported::CharType, start, self.pos);
            }
            _ => {
                self.pos = start + 1;
                self.eat_word_chars();
                let name = self.src[start + 1..self.pos].to_string();
                self.first_quote.get_or_insert(self.out.tokens.len());
                self.push(TokenKind::Label(name), start, self.pos);
                return;
            }
        }
        self.push(TokenKind::Error, start, self.pos);
    }

    /// Keep `'ident` as a [`TokenKind::Label`] only where ch. 01 §8.1 allows a label: after
    /// `break` or `continue`, or followed by `:` at the start of a statement (after `{`, `}`,
    /// `;` or at the start of the text). The parser refuses a label definition before anything
    /// but `loop`, `while` or `for` (`E0234`). Everything else is a lifetime (`E0227`).
    fn classify_quotes(&mut self) {
        let Some(first) = self.first_quote else { return };
        for i in first..self.out.tokens.len() {
            if !matches!(self.out.tokens[i].kind, TokenKind::Label(_)) {
                continue;
            }
            let prev = i.checked_sub(1).map(|j| &self.out.tokens[j].kind);
            let next = self.out.tokens.get(i + 1).map(|t| &t.kind);
            let reference = matches!(prev, Some(TokenKind::Kw(Kw::Break | Kw::Continue)));
            let definition = matches!(next, Some(TokenKind::Punct(Punct::Colon)))
                && matches!(
                    prev,
                    None | Some(TokenKind::Punct(
                        Punct::LBrace | Punct::RBrace | Punct::Semi | Punct::RBracket
                    ))
                );
            if !(reference || definition) {
                let (lo, hi) = (self.out.tokens[i].span.lo as usize, self.out.tokens[i].span.hi as usize);
                self.unsupported(Unsupported::Lifetimes, lo, hi);
                self.out.tokens[i].kind = TokenKind::Error;
            }
        }
    }

    fn non_ascii(&mut self) {
        let start = self.pos;
        let ch = self.src[start..].chars().next().expect("in bounds");
        if ch.is_alphabetic() {
            while let Some(c) = self.src[self.pos..].chars().next() {
                if c.is_alphanumeric() || c == '_' {
                    self.pos += c.len_utf8();
                } else {
                    break;
                }
            }
            self.unsupported(Unsupported::UnicodeIdentifiers, start, self.pos);
        } else {
            self.pos += ch.len_utf8();
            self.error(
                codes::UNEXPECTED_CHAR,
                start,
                self.pos,
                format!(
                    "unexpected character `{}` (U+{:04X}); only ASCII space, tab, LF and CRLF are \
                     whitespace",
                    ch, ch as u32
                ),
            );
        }
        self.push(TokenKind::Error, start, self.pos);
    }

    fn punct(&mut self) {
        let start = self.pos;
        let rest = &self.src[start..];
        if let Some(p) = Punct::prefix(rest) {
            self.pos += p.as_str().len();
            self.push(TokenKind::Punct(p), start, self.pos);
            return;
        }
        let ch = rest.chars().next().expect("in bounds");
        self.pos += ch.len_utf8();
        let msg = if ch.is_ascii_graphic() {
            format!("unexpected character `{ch}`")
        } else {
            format!(
                "unexpected character U+{:04X}; only ASCII space, tab, LF and CRLF are whitespace",
                ch as u32
            )
        };
        self.error(codes::UNEXPECTED_CHAR, start, self.pos, msg);
        self.push(TokenKind::Error, start, self.pos);
    }
}

enum IntError {
    Malformed(String),
    Unsupported(Unsupported),
}

/// Validate one alphanumeric run that starts with a digit (ch. 01 §1 integer literals).
fn parse_int_literal(text: &str) -> Result<IntToken, IntError> {
    let (radix, base, body, prefix) = if let Some(b) = text.strip_prefix("0x") {
        (Radix::Hex, 16, b, "0x")
    } else if let Some(b) = text.strip_prefix("0o") {
        (Radix::Oct, 8, b, "0o")
    } else if let Some(b) = text.strip_prefix("0b") {
        (Radix::Bin, 2, b, "0b")
    } else {
        (Radix::Dec, 10, text, "")
    };
    let is_digit_char = |c: u8| {
        c == b'_' || if radix == Radix::Hex { c.is_ascii_hexdigit() } else { c.is_ascii_digit() }
    };
    // Strip an explicit big-integer suffix first: its initial B is a hex digit.
    let split = if let Some(digits) = body.strip_suffix("BigInt").or_else(|| body.strip_suffix("BigUint")) {
        digits.len()
    } else {
        body.bytes().position(|c| !is_digit_char(c)).unwrap_or(body.len())
    };
    let (digits, suffix) = body.split_at(split);
    if !digits.bytes().any(|c| c != b'_') {
        return Err(IntError::Malformed(format!("no digit after `{prefix}`")));
    }
    for c in digits.chars() {
        if c != '_' && c.to_digit(base).is_none() {
            let name = match radix {
                Radix::Bin => "binary",
                Radix::Oct => "octal",
                Radix::Dec => "decimal",
                Radix::Hex => "hexadecimal",
            };
            return Err(IntError::Malformed(format!("digit `{c}` is not valid in a {name} literal")));
        }
    }
    let db = digits.as_bytes();
    for (i, &c) in db.iter().enumerate() {
        if c == b'_' {
            let between = i > 0 && i + 1 < db.len() && db[i - 1] != b'_' && db[i + 1] != b'_';
            if !between {
                return Err(IntError::Malformed("`_` may only separate two digits".to_string()));
            }
        }
    }
    let suffix = match suffix {
        "" => None,
        "BigInt" => Some(IntSuffix::BigInt),
        "BigUint" => Some(IntSuffix::BigUint),
        s => match IntType::lookup(s) {
            Some(t) => Some(IntSuffix::Machine(t)),
            None => {
                return Err(match s {
                    "isize" => IntError::Unsupported(Unsupported::WideIntegers),
                    "f32" | "f64" => IntError::Unsupported(Unsupported::FloatingPoint),
                    _ => IntError::Malformed(format!("unknown suffix `{s}`")),
                })
            }
        },
    };
    let clean;
    let digits = if digits.contains('_') {
        clean = digits.replace('_', "");
        clean.as_str()
    } else {
        digits
    };
    let value = if radix == Radix::Dec {
        let digits = digits.trim_start_matches('0');
        if digits.is_empty() { "0".into() } else { digits.to_owned() }
    } else {
        to_decimal(digits, base)
    };
    Ok(IntToken { value, radix, suffix })
}

/// Convert validated digits of `radix` to a decimal string without leading zeros.
fn to_decimal(digits: &str, radix: u32) -> String {
    if let Ok(n) = u64::from_str_radix(digits, radix) {
        return n.to_string();
    }
    const LIMB: u64 = 1_000_000_000;
    // The most digits whose value fits in 32 bits, so a limb's product fits in 64.
    let group = match radix {
        16 => 8,
        8 => 10,
        2 => 32,
        _ => 9,
    };
    // Little-endian base-10⁹ limbs.
    let mut limbs: Vec<u64> = vec![0];
    // Only the first group can be short.
    let (first, rest) = digits.split_at(digits.len() % group);
    for chunk in std::iter::once(first.as_bytes()).chain(rest.as_bytes().chunks(group)) {
        let mut carry = 0;
        let mut scale = 1;
        for &c in chunk {
            carry = carry * u64::from(radix) + u64::from(char::from(c).to_digit(radix).expect("validated digit"));
            scale *= u64::from(radix);
        }
        for limb in limbs.iter_mut() {
            let v = *limb * scale + carry;
            *limb = v % LIMB;
            carry = v / LIMB;
        }
        while carry > 0 {
            limbs.push(carry % LIMB);
            carry /= LIMB;
        }
    }
    let mut out = limbs.last().expect("non-empty").to_string();
    for limb in limbs.iter().rev().skip(1) {
        out.push_str(&format!("{limb:09}"));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(src: &str) -> Vec<TokenKind> {
        lex(FileId(0), src).tokens.into_iter().map(|t| t.kind).collect()
    }

    fn codes(src: &str) -> Vec<String> {
        lex(FileId(0), src).diags.iter().map(|d| d.code.clone()).collect()
    }

    #[test]
    fn decimal_conversion() {
        assert_eq!(to_decimal("0", 10), "0");
        assert_eq!(to_decimal("007", 10), "7");
        assert_eq!(to_decimal("ff", 16), "255");
        assert_eq!(to_decimal("ffffffffffffffff", 16), "18446744073709551615");
        assert_eq!(
            to_decimal("100000000000000000000000000000000", 16),
            "340282366920938463463374607431768211456"
        );
        assert_eq!(to_decimal("1010", 2), "10");
        // Every split into a short first group and full ones, checked against u128.
        for (radix, digits) in [(16, "f0e1d2c3b4a5968778695a4b3c2d1e0f"), (8, "3777777777777777777777777777777777777777"), (2, &"10".repeat(64))] {
            for n in 1..=digits.len() {
                let expected = u128::from_str_radix(&digits[..n], radix).unwrap().to_string();
                assert_eq!(to_decimal(&digits[..n], radix), expected);
            }
        }
        assert_eq!(to_decimal("17", 8), "15");
        assert_eq!(to_decimal("1000000000", 10), "1000000000");
    }

    #[test]
    fn literals() {
        let k = kinds("1_000 0xFFu8 0o17 0b1010 7usize 0xFFBigInt 42BigUint");
        let ints: Vec<_> = k
            .iter()
            .filter_map(|t| match t {
                TokenKind::Int(i) => Some((i.value.as_str(), i.suffix)),
                _ => None,
            })
            .collect();
        assert_eq!(
            ints,
            vec![
                ("1000", None),
                ("255", Some(IntSuffix::Machine(IntType::U8))),
                ("15", None),
                ("10", None),
                ("7", Some(IntSuffix::Machine(IntType::Usize))),
                ("255", Some(IntSuffix::BigInt)),
                ("42", Some(IntSuffix::BigUint)),
            ]
        );
        for bad in ["0x", "0b102", "1__0", "1_", "1_u8", "0x_1", "12u7", "0o8", "1e5", "0B1"] {
            assert_eq!(codes(bad), vec![codes::MALFORMED_INT], "{bad}");
            assert_eq!(kinds(bad), vec![TokenKind::Error, TokenKind::Eof], "{bad}");
        }
        // 0.2: `u128` and `i128` are integer types; `isize` stays excluded.
        assert!(codes("5i128 7u128").is_empty());
        assert_eq!(codes("5isize"), vec!["E0218"]);
        assert_eq!(lex(FileId(0), "1isize").diags.iter().next().unwrap().message, "not supported in 0.2: `isize`");
        assert_eq!(codes("1.5"), vec!["E0217"]);
        assert_eq!(codes("2f64"), vec!["E0217"]);
    }

    #[test]
    fn punctuation_dispatch_matches_longest_spelling() {
        assert_eq!(Punct::prefix(""), None);
        assert_eq!(Punct::prefix("$"), None);
        for &first in Punct::SYMBOLS {
            assert_eq!(Punct::prefix(first.as_str()), Some(first));
            for &second in Punct::SYMBOLS {
                let text = format!("{}{}", first.as_str(), second.as_str());
                let longest = Punct::SYMBOLS.iter().copied()
                    .filter(|p| text.starts_with(p.as_str()))
                    .max_by_key(|p| p.as_str().len());
                assert_eq!(Punct::prefix(&text), longest, "{text}");
            }
        }
    }

    #[test]
    fn longest_match_and_as_wrap() {
        let p = |s: &str| -> Vec<&'static str> {
            kinds(s)
                .into_iter()
                .filter_map(|t| match t {
                    TokenKind::Punct(p) => Some(p.as_str()),
                    TokenKind::Kw(k) => Some(k.as_str()),
                    TokenKind::Ident(_) => Some("id"),
                    _ => None,
                })
                .collect()
        };
        assert_eq!(p("a <==> b ==> c"), vec!["id", "<==>", "id", "==>", "id"]);
        assert_eq!(p("x <<= 1 >>= <<% <<"), vec!["id", "<<=", ">>=", "<<%", "<<"]);
        assert_eq!(p("x as% u8"), vec!["id", "as%", "u8"]);
        assert_eq!(p("x as %"), vec!["id", "as", "%"]);
        assert_eq!(p("bas%"), vec!["id", "%"]);
        assert_eq!(p("0..n"), vec!["..", "id"]);
        assert_eq!(p("a||b|c"), vec!["id", "||", "id", "|", "id"]);
        assert_eq!(p("<< %"), vec!["<<", "%"]);
    }

    #[test]
    fn comments_and_strings() {
        let l = lex(FileId(0), "/// doc\n// line\n/* a /* nested */ b */ x \"a\\n\\x41\\0\"");
        assert!(l.diags.is_empty());
        let kinds: Vec<_> = l.comments.iter().map(|c| c.kind).collect();
        assert_eq!(kinds, vec![CommentKind::Doc, CommentKind::Line, CommentKind::Block]);
        match &l.tokens[1].kind {
            TokenKind::Str(s) => assert_eq!(s.bytes, b"a\nA\0"),
            other => panic!("{other:?}"),
        }
        assert_eq!(codes("/* /* */"), vec![codes::UNTERMINATED_BLOCK_COMMENT]);
        assert_eq!(codes("\"abc"), vec![codes::UNTERMINATED_STRING]);
        assert_eq!(codes("\"a\\qb\""), vec![codes::MALFORMED_ESCAPE]);
        assert_eq!(codes("\"\\x4g\""), vec![codes::MALFORMED_ESCAPE]);
        let d = lex(FileId(0), "x \"a\\qb\"").diags.into_vec();
        assert_eq!((d[0].span.lo, d[0].span.hi), (2, 3), "reported at the opening quote");
    }

    #[test]
    fn source_text_errors() {
        assert_eq!(codes("\u{FEFF}fn"), vec![codes::BYTE_ORDER_MARK]);
        assert_eq!(codes("a\rb"), vec![codes::BARE_CR]);
        assert!(codes("a\r\nb").is_empty());
        assert_eq!(codes("a\0b"), vec![codes::NUL_BYTE]);
        assert_eq!(codes("// x\0"), vec![codes::NUL_BYTE]);
        assert_eq!(codes("a $ b"), vec![codes::UNEXPECTED_CHAR]);
        assert_eq!(codes("a\u{0C}b"), vec![codes::UNEXPECTED_CHAR]);
        assert_eq!(codes("a\u{A0}b"), vec![codes::UNEXPECTED_CHAR]);
        assert_eq!(codes("café"), vec!["E0225"]);
        assert_eq!(codes("'a'"), vec!["E0226"]);
        assert_eq!(codes("'a"), vec!["E0227"]);
        // Comments and strings may contain any Unicode text.
        assert!(codes("// café ✓\n\"✓\"").is_empty());
    }

    #[test]
    fn labels_lifetimes_and_tuple_indices() {
        let labels = |s: &str| -> Vec<String> {
            kinds(s)
                .into_iter()
                .filter_map(|t| match t {
                    TokenKind::Label(n) => Some(n),
                    _ => None,
                })
                .collect()
        };
        // A label stands before `:` at the start of a statement, or after `break`/`continue`.
        assert_eq!(labels("'outer: loop { break 'outer; continue 'outer; }"), ["outer", "outer", "outer"]);
        assert_eq!(labels("{ 'a: while x {} } 'b: for i in v {} #[unroll] 'c: while y {}"), ["a", "b", "c"]);
        assert!(codes("'outer: loop { break 'outer; }").is_empty());
        // Everywhere else a quote and a word is a lifetime.
        for s in ["fn f<'a>()", "&'a u8", "T: 'static", "x = 'a;", "f('a: u8)"] {
            assert!(codes(s).iter().all(|c| c == "E0227") && !codes(s).is_empty(), "{s}");
            assert!(labels(s).is_empty(), "{s}");
        }
        assert_eq!(lex(FileId(0), "&'a u8").diags.iter().next().unwrap().message, "not supported in 0.2: lifetimes");
        // `t.0.1` is two tuple fields, not a float; `1.5` still is one.
        assert_eq!(
            kinds("t.0.1").iter().map(|k| matches!(k, TokenKind::Int(_))).collect::<Vec<_>>(),
            [false, false, true, false, true, false]
        );
        assert!(codes("t.0.1").is_empty());
        assert_eq!(codes("x = 1.5"), vec!["E0217"]);
        // New punctuation.
        let p: Vec<_> = kinds("a..=b c? v@ d..e")
            .into_iter()
            .filter_map(|t| match t {
                TokenKind::Punct(p) => Some(p.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(p, ["..=", "?", "@", ".."]);
    }

    #[test]
    fn crlf_line_comment_excludes_cr() {
        let src = "// x\r\nfn";
        let l = lex(FileId(0), src);
        let c = &l.comments[0];
        assert_eq!(&src[c.span.lo as usize..c.span.hi as usize], "// x");
    }
}

#[cfg(test)]
mod byte_string_tests {
    use super::*;

    #[test]
    fn raw_runs_and_escapes_keep_utf8_and_the_first_error_after_the_limit() {
        let mixed = lex(FileId(1), r#"b"東京\xFFλ\né""#);
        let TokenKind::ByteString(s) = &mixed.tokens[0].kind else { panic!("{mixed:?}") };
        assert_eq!(s.bytes, ["東京".as_bytes(), &[255], "λ\né".as_bytes()].concat());

        let prefix = format!("b\"{}\\xFF\\n", "🌱".repeat(65536));
        for (tail, code) in [
            ("\"", codes::BYTE_STRING_TOO_LONG),
            ("\\q\\xQQ\"", codes::MALFORMED_ESCAPE),
            ("\\q", codes::UNTERMINATED_STRING),
        ] {
            let source = format!("{prefix}{tail}");
            let result = lex(FileId(1), &source);
            assert_eq!(result.diags.len(), 1);
            let d = result.diags.iter().next().unwrap();
            assert_eq!(d.code, code);
            if code == codes::MALFORMED_ESCAPE {
                assert_eq!(d.labels[0].0.lo as usize, prefix.len());
            }
            assert_eq!(result.tokens[0].kind, TokenKind::Error);
            assert_eq!(result.tokens[0].span.hi as usize, source.len());
        }
    }

    #[test]
    fn limit_counts_decoded_bytes_and_errors_preserve_the_token_extent() {
        let valid = format!("b\"{}\\xFF\"", "a".repeat(65534));
        let lexed = lex(FileId(0), &valid);
        assert!(matches!(&lexed.tokens[0].kind, TokenKind::ByteString(s) if s.bytes.len() == 65535));
        let too_long = format!("b\"{}é\"", "a".repeat(65534));
        for (source, code) in [(too_long.as_str(), codes::BYTE_STRING_TOO_LONG), (r#"b"\xQZ""#, codes::MALFORMED_ESCAPE)] {
            let lexed = lex(FileId(0), source);
            assert!(lexed.diags.iter().any(|d| d.code == code));
            assert_eq!(lexed.tokens[0].kind, TokenKind::Error);
            assert_eq!(lexed.tokens[0].span.hi as usize, source.len());
        }
    }
}
