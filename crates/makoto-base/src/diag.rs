//! Diagnostics (`kotowari/05-toolchain.md` §10): every diagnostic has a stable code, a primary
//! span and a message, and a machine-readable rendering.

use crate::span::{SourceMap, Span};
use serde_json::{json, Value};
use std::borrow::Cow;
use std::fmt::Write;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Severity {
    Note,
    Warning,
    Error,
}

impl Severity {
    pub fn as_str(self) -> &'static str {
        match self {
            Severity::Note => "note",
            Severity::Warning => "warning",
            Severity::Error => "error",
        }
    }
}

/// One diagnostic. `code` is stable across releases, e.g. `E0301`; the letter gives the area
/// (`E` front end, `S` Shimenawa, `U` Ukehi, `W` Saniwa, `O` Ofuda/policy, `K` Kamotsu,
/// `H` Harae), and codes are documented where they are defined.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub severity: Severity,
    pub code: String,
    pub message: String,
    pub span: Span,
    /// Secondary labelled locations.
    pub labels: Vec<(Span, String)>,
    pub notes: Vec<String>,
}

impl Diagnostic {
    pub fn error(code: &str, span: Span, message: impl Into<String>) -> Self {
        Self::new(Severity::Error, code, span, message)
    }

    pub fn warning(code: &str, span: Span, message: impl Into<String>) -> Self {
        Self::new(Severity::Warning, code, span, message)
    }

    pub fn new(severity: Severity, code: &str, span: Span, message: impl Into<String>) -> Self {
        Diagnostic {
            severity,
            code: code.to_string(),
            message: message.into(),
            span,
            labels: Vec::new(),
            notes: Vec::new(),
        }
    }

    pub fn with_label(mut self, span: Span, text: impl Into<String>) -> Self {
        self.labels.push((span, text.into()));
        self
    }

    pub fn with_note(mut self, text: impl Into<String>) -> Self {
        self.notes.push(text.into());
        self
    }

    /// Human-readable rendering:
    /// ```text
    /// error[E0301]: mismatched types
    ///   --> src/main.mkt:3:9
    ///    |
    ///  3 |     let x: u8 = true;
    ///    |         ^
    ///    = note: ...
    /// ```
    pub fn render(&self, sm: &SourceMap) -> String {
        let mut out = String::new();
        self.render_into(&mut out, sm);
        out
    }

    fn render_into(&self, out: &mut String, sm: &SourceMap) {
        writeln!(out, "{}[{}]: {}", self.severity.as_str(), visible(&self.code, false), visible(&self.message, true)).unwrap();
        render_location(out, sm, self.span, None);
        for (span, text) in &self.labels {
            render_location(out, sm, *span, Some(text));
        }
        for note in &self.notes {
            writeln!(out, "   = note: {}", visible(note, true)).unwrap();
        }
    }

    /// Machine-readable rendering (`--message-format json`), one object per diagnostic.
    pub fn to_json(&self, sm: &SourceMap) -> Value {
        let loc = |span: Span| -> Value {
            match sm.file(span.file) {
                Some(f) => {
                    let a = f.line_col(span.lo);
                    let b = f.line_col(span.hi);
                    json!({ "file": f.path, "line": a.line, "column": a.col,
                            "end_line": b.line, "end_column": b.col })
                }
                None => Value::Null,
            }
        };
        let mut value = json!({
            "severity": self.severity.as_str(),
            "code": self.code,
            "message": self.message,
        });
        value["location"] = loc(self.span);
        value["labels"] = self.labels.iter().map(|(s, t)| {
            let mut label = json!({});
            label["location"] = loc(*s);
            label["text"] = t.as_str().into();
            label
        }).collect();
        value["notes"] = json!(self.notes);
        value
    }
}

// Render controls visibly in terminal diagnostics, leaving stored text and
// machine-readable fields untouched. Notes and messages can span lines.
fn visible(text: &str, multiline: bool) -> Cow<'_, str> {
    // A non-short-circuiting fold lets the compiler check bytes in parallel.
    // All controls and non-ASCII text still take the scalar path below.
    if text.as_bytes().iter().fold(true, |ok, byte| ok & (b' '..=b'~').contains(byte)) {
        return Cow::Borrowed(text);
    }
    let mut out = String::new();
    let mut start = 0;
    for (i, ch) in text.char_indices() {
        if multiline && matches!(ch, '\n' | '\t') {
            continue;
        }
        if ch.is_control() || matches!(ch, '\u{061c}' | '\u{200e}' | '\u{200f}' | '\u{2028}'..='\u{202e}' | '\u{2066}'..='\u{2069}') {
            out.push_str(&text[start..i]);
            out.extend(ch.escape_default());
            start = i + ch.len_utf8();
        }
    }
    if start == 0 {
        return Cow::Borrowed(text);
    }
    out.push_str(&text[start..]);
    Cow::Owned(out)
}

fn render_location(out: &mut String, sm: &SourceMap, span: Span, label: Option<&str>) {
    let Some(file) = sm.file(span.file) else {
        if let Some(l) = label {
            writeln!(out, "   = {}", visible(l, false)).unwrap();
        }
        return;
    };
    let lc = file.line_col(span.lo);
    writeln!(out, "  --> {}:{}:{}", visible(&file.path, false), lc.line, lc.col).unwrap();
    let text = file.line_text(lc.line);
    // Bound the excerpt, including the indent and underline, even when a
    // generated file contains a whole program on one line.
    const WIDTH: usize = 240;
    let start = file.line_start(lc.line);
    let at = text.floor_char_boundary((span.lo as usize).saturating_sub(start));
    let (begin, end) = if text.len() <= WIDTH {
        (0, text.len())
    } else if file.columns_are_bytes() {
        let begin = at.saturating_sub(WIDTH / 3);
        (begin, begin.saturating_add(WIDTH).min(text.len()))
    } else {
        let begin = if text.chars().nth(WIDTH).is_some() {
            text[..at].char_indices().rev().nth(WIDTH / 3 - 1).map_or(0, |(i, _)| i)
        } else {
            0
        };
        let end = text[begin..].char_indices().nth(WIDTH).map_or(text.len(), |(i, _)| begin + i);
        (begin, end)
    };
    let hi = (span.hi as usize).saturating_sub(start);
    // Only an end past the visible line needs a second lookup to distinguish
    // its terminator (or EOF) from a different line.
    let stop = if hi <= text.len() || file.line_col(span.hi).line == lc.line {
        text.floor_char_boundary(hi).clamp(at, end)
    } else {
        at
    };
    let left = visible(&text[begin..at], false);
    let marked = visible(&text[at..stop], false);
    let right = visible(&text[stop..end], false);
    let prefix = if begin > 0 { "…" } else { "" };
    let suffix = if end < text.len() { "…" } else { "" };
    let gutter = lc.line.to_string();
    let pad = gutter.len();
    let indent = usize::from(begin > 0) + left.chars().count();
    let width = marked.chars().count().max(1);
    writeln!(out, " {:pad$} |\n {gutter} | {prefix}{left}{marked}{right}{suffix}", "").unwrap();
    write!(out, " {:pad$} | ", "").unwrap();
    out.extend(std::iter::repeat_n(' ', indent));
    out.extend(std::iter::repeat_n('^', width));
    if let Some(l) = label {
        write!(out, " {}", visible(l, false)).unwrap();
    }
    out.push('\n');
}

/// An accumulating sink of diagnostics.
#[derive(Clone, Debug, Default)]
pub struct Diagnostics {
    items: Vec<Diagnostic>,
}

impl Diagnostics {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(&mut self, d: Diagnostic) {
        self.items.push(d);
    }

    pub fn error(&mut self, code: &str, span: Span, message: impl Into<String>) {
        self.push(Diagnostic::error(code, span, message));
    }

    pub fn extend(&mut self, other: Diagnostics) {
        self.items.extend(other.items);
    }

    pub fn has_errors(&self) -> bool {
        self.items.iter().any(|d| d.severity == Severity::Error)
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn iter(&self) -> impl Iterator<Item = &Diagnostic> {
        self.items.iter()
    }

    pub fn into_vec(self) -> Vec<Diagnostic> {
        self.items
    }

    pub fn render(&self, sm: &SourceMap) -> String {
        let mut out = String::new();
        for (i, diagnostic) in self.items.iter().enumerate() {
            if i > 0 {
                out.push('\n');
            }
            diagnostic.render_into(&mut out, sm);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ascii_excerpts_preserve_clipping_and_multiline_carets() {
        let mut sm = SourceMap::new();
        let id = sm.add("ascii.mkt", format!("{}\r\n{}\r\nlast", "a".repeat(240), "b".repeat(320)));
        let render = |lo, hi| Diagnostic::error("E1", Span::new(id, lo, hi), "bad").render(&sm);
        assert!(render(160, 240).contains(&format!(" | {}\n", "a".repeat(240))));
        let clipped = render(342, 562);
        assert!(clipped.contains(&format!(" | …{}…\n", "b".repeat(240))));
        assert!(clipped.ends_with(&format!(" | {}{}\n", " ".repeat(81), "^".repeat(160))));
        assert!(render(560, 563).ends_with("^^\n")); // LF of the CRLF
        assert!(render(560, 564).ends_with(" ^\n")); // next line
        assert!(render(564, u32::MAX).ends_with("^^^^\n"));
    }

    #[test]
    fn printable_ascii_filter_never_passes_a_control_byte() {
        for byte in 0..=127u8 {
            let ch = char::from(byte);
            let text = format!("{}{}~", " ".repeat(80), ch);
            for multiline in [false, true] {
                let expected = if ch.is_control() && !(multiline && matches!(ch, '\n' | '\t')) {
                    format!("{}{}~", " ".repeat(80), ch.escape_default())
                } else {
                    text.clone()
                };
                assert_eq!(visible(&text, multiline), expected);
            }
        }
    }

    #[test]
    fn bounded_excerpt_preserves_unicode_positions_and_caret() {
        let mut sm = SourceMap::new();
        let text = format!("first\n{}target{}", "東京".repeat(5000), "🗻".repeat(10_000));
        let offset = text.find("target").unwrap() as u32;
        let id = sm.add("long.mkt", text);
        let d = Diagnostic::error("E0001", Span::new(id, offset, offset + 6), "problem");
        let rendered = d.render(&sm);
        assert!(rendered.contains("long.mkt:2:10001\n"));
        assert!(rendered.contains(" | …東京"));
        assert!(rendered.contains("🗻…\n"));
        assert!(rendered.len() < 1500);
        let source = rendered.lines().nth(3).unwrap();
        let marker = rendered.lines().nth(4).unwrap();
        assert_eq!(source.split_once("target").unwrap().0.chars().count(), marker.find('^').unwrap());
        assert!(marker.ends_with("^^^^^^"));
        assert_eq!(d.to_json(&sm)["location"]["end_column"], 10007);
        let wide = Diagnostic::error("E0001", Span::new(id, 6, u32::MAX), "wide");
        assert!(wide.render(&sm).len() < 1500);
    }

    #[test]
    fn terminal_controls_are_visible_and_machine_fields_are_original() {
        let mut sm = SourceMap::new();
        let id = sm.add("file\r.mkt", "a\u{1b}β\u{202e}");
        let d = Diagnostic::error("E0001", Span::new(id, 3, 4), "message\u{9b}")
            .with_label(Span::DUMMY, "label\u{1b}")
            .with_note("note\u{2066}");
        let r = d.render(&sm);
        assert!(!r.chars().any(|c| (c.is_control() && c != '\n') || matches!(c, '\u{202e}' | '\u{2066}')));
        assert!(r.contains(r"file\r.mkt:1:3"));
        assert!(r.contains(r"a\u{1b}β\u{202e}"));
        assert!(r.contains("   |        ^\n"));
        let j = d.to_json(&sm);
        assert_eq!(j["message"], "message\u{9b}");
        assert_eq!(j["location"]["file"], "file\r.mkt");
        assert_eq!(j["labels"][0]["text"], "label\u{1b}");
        assert_eq!(j["notes"][0], "note\u{2066}");
    }

    #[test]
    fn joined_diagnostics_keep_the_original_separators() {
        let sm = SourceMap::new();
        let mut diagnostics = Diagnostics::new();
        assert_eq!(diagnostics.render(&sm), "");
        diagnostics.error("E1", Span::DUMMY, "one");
        diagnostics.error("E2", Span::DUMMY, "two");
        assert_eq!(diagnostics.render(&sm), "error[E1]: one\n\nerror[E2]: two\n");
    }

    #[test]
    fn renders_with_caret() {
        let mut sm = SourceMap::new();
        let id = sm.add("src/main.mkt", "fn main() {\n    let x: u8 = true;\n}\n");
        let d = Diagnostic::error("E0301", Span::new(id, 28, 32), "mismatched types")
            .with_note("expected `u8`, found `bool`");
        let r = d.render(&sm);
        assert!(r.starts_with("error[E0301]: mismatched types\n  --> src/main.mkt:2:17\n"));
        assert!(r.contains("                ^^^^\n"));
        assert!(r.contains("= note: expected `u8`, found `bool`"));
        let j = d.to_json(&sm);
        assert_eq!(j["location"]["line"], 2);
        assert_eq!(j["code"], "E0301");
    }
}
