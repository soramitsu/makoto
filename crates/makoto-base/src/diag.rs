//! Diagnostics (`kotowari/05-toolchain.md` §10): every diagnostic has a stable code, a primary
//! span and a message, and a machine-readable rendering.

use crate::span::{SourceMap, Span};
use serde_json::{json, Value};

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
        let mut out = format!("{}[{}]: {}\n", self.severity.as_str(), self.code, self.message);
        render_location(&mut out, sm, self.span, None);
        for (span, text) in &self.labels {
            render_location(&mut out, sm, *span, Some(text));
        }
        for note in &self.notes {
            out.push_str(&format!("   = note: {note}\n"));
        }
        out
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
        json!({
            "severity": self.severity.as_str(),
            "code": self.code,
            "message": self.message,
            "location": loc(self.span),
            "labels": self.labels.iter()
                .map(|(s, t)| json!({ "location": loc(*s), "text": t }))
                .collect::<Vec<_>>(),
            "notes": self.notes,
        })
    }
}

fn render_location(out: &mut String, sm: &SourceMap, span: Span, label: Option<&String>) {
    let Some(file) = sm.file(span.file) else {
        if let Some(l) = label {
            out.push_str(&format!("   = {l}\n"));
        }
        return;
    };
    let lc = file.line_col(span.lo);
    out.push_str(&format!("  --> {}:{}:{}\n", file.path, lc.line, lc.col));
    let text = file.line_text(lc.line);
    let gutter = lc.line.to_string();
    let pad = " ".repeat(gutter.len());
    out.push_str(&format!(" {pad} |\n {gutter} | {text}\n"));
    let end_col = {
        let end = file.line_col(span.hi);
        if end.line == lc.line && end.col > lc.col {
            end.col
        } else {
            lc.col + 1
        }
    };
    let carets = "^".repeat((end_col - lc.col).max(1) as usize);
    let indent = " ".repeat(lc.col as usize - 1);
    match label {
        Some(l) => out.push_str(&format!(" {pad} | {indent}{carets} {l}\n")),
        None => out.push_str(&format!(" {pad} | {indent}{carets}\n")),
    }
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
        self.items.iter().map(|d| d.render(sm)).collect::<Vec<_>>().join("\n")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
