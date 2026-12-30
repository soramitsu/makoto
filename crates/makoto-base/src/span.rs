//! Source files and positions.

use serde::{Deserialize, Serialize};

/// Index of a file in a [`SourceMap`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct FileId(pub u32);

/// A half-open byte range `[lo, hi)` in one source file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Span {
    pub file: FileId,
    pub lo: u32,
    pub hi: u32,
}

impl Span {
    pub const fn new(file: FileId, lo: u32, hi: u32) -> Self {
        Span { file, lo, hi }
    }

    /// A span for compiler-generated constructs that have no source text.
    pub const DUMMY: Span = Span { file: FileId(u32::MAX), lo: 0, hi: 0 };

    pub fn is_dummy(&self) -> bool {
        self.file.0 == u32::MAX
    }

    /// The smallest span covering both. Both must be in the same file.
    pub fn to(self, other: Span) -> Span {
        if self.is_dummy() {
            return other;
        }
        if other.is_dummy() || other.file != self.file {
            return self;
        }
        Span { file: self.file, lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }
}

/// 1-based line and column (column counts Unicode scalar values).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LineCol {
    pub line: u32,
    pub col: u32,
}

/// One source file. `path` is package-relative and uses `/` separators, so that nothing derived
/// from it depends on where the package is checked out.
#[derive(Clone, Debug)]
pub struct SourceFile {
    pub path: String,
    /// Source positions index this snapshot. Construct a new file to change its text.
    pub text: String,
    line_starts: Vec<u32>,
    // ASCII columns are byte counts. Otherwise index only long lines, by
    // absolute byte offset and the number of preceding scalars on that line.
    columns: Option<Vec<(u32, u32)>>,
}

const COLUMN_STRIDE: usize = 256;

impl SourceFile {
    pub fn new(path: impl Into<String>, text: impl Into<String>) -> Self {
        let text = text.into();
        let mut line_starts = vec![0u32];
        // Only offsets representable by Span may enter either index.
        let indexed = &text[..text.floor_char_boundary(u32::MAX as usize)];
        line_starts.extend(indexed.match_indices('\n').map(|(i, _)| i as u32 + 1));
        let columns = (!indexed.is_ascii()).then(|| {
            let mut points = Vec::new();
            for (i, &start) in line_starts.iter().enumerate() {
                let end = line_starts.get(i + 1).map_or(indexed.len(), |&n| n as usize);
                let mut at = start as usize;
                let mut count = 0;
                while end - at > COLUMN_STRIDE {
                    let next = indexed.floor_char_boundary(at + COLUMN_STRIDE);
                    count += indexed[at..next].chars().count() as u32;
                    points.push((next as u32, count));
                    at = next;
                }
            }
            points
        });
        SourceFile { path: path.into(), text, line_starts, columns }
    }

    /// Offsets past EOF clamp to EOF. An offset inside a Unicode scalar
    /// identifies that scalar, matching the column of its first byte.
    pub fn line_col(&self, offset: u32) -> LineCol {
        let offset = self.text.floor_char_boundary(offset as usize) as u32;
        let line = match self.line_starts.binary_search(&offset) {
            Ok(i) => i,
            Err(i) => i - 1,
        };
        let start = self.line_starts[line];
        let count = match &self.columns {
            None => offset - start,
            Some(points) => {
                let (at, before) = if (offset - start) as usize > COLUMN_STRIDE {
                    let end = points.partition_point(|&(pos, _)| pos <= offset);
                    points[..end].last().copied().unwrap_or((start, 0))
                } else {
                    (start, 0)
                };
                before + self.text[at as usize..offset as usize].chars().count() as u32
            }
        };
        LineCol { line: line as u32 + 1, col: count.saturating_add(1) }
    }

    /// True when the ASCII check at construction covered the entire file.
    pub(crate) fn columns_are_bytes(&self) -> bool {
        self.columns.is_none() && self.text.len() <= u32::MAX as usize
    }

    pub(crate) fn line_start(&self, line: u32) -> usize {
        let i = (line as usize).saturating_sub(1);
        self.line_starts.get(i).map_or(self.text.len(), |&start| start as usize)
    }

    /// The text of the 1-based line, without its line terminator.
    pub fn line_text(&self, line: u32) -> &str {
        let start = self.line_start(line);
        let end = self.line_start(line.max(1).saturating_add(1));
        self.text[start..end].trim_end_matches(['\n', '\r'])
    }
}

/// All source files of a package.
#[derive(Clone, Debug, Default)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}

impl SourceMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add(&mut self, path: impl Into<String>, text: impl Into<String>) -> FileId {
        self.files.push(SourceFile::new(path, text));
        FileId(self.files.len() as u32 - 1)
    }

    pub fn file(&self, id: FileId) -> Option<&SourceFile> {
        self.files.get(id.0 as usize)
    }

    pub fn files(&self) -> impl Iterator<Item = (FileId, &SourceFile)> {
        self.files.iter().enumerate().map(|(i, f)| (FileId(i as u32), f))
    }

    pub fn snippet(&self, span: Span) -> &str {
        match self.file(span.file) {
            Some(f) => f.text.get(span.lo as usize..span.hi as usize).unwrap_or(""),
            None => "",
        }
    }

    /// `path:line:col` of the start of the span, or `<generated>`.
    pub fn location(&self, span: Span) -> String {
        match self.file(span.file) {
            Some(f) => {
                let lc = f.line_col(span.lo);
                format!("{}:{}:{}", f.path, lc.line, lc.col)
            }
            None => "<generated>".to_string(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_columns_across_checkpoints_and_partial_offsets() {
        for text in [
            String::new(),
            format!("{}\r\n{}\n", "abc".repeat(300), "z".repeat(900)),
            format!("{}🌱{}\n\n{}\r\nend", "x".repeat(255), "é東京".repeat(90), "a\u{301}😀".repeat(160)),
        ] {
            let file = SourceFile::new("main.mkt", &text);
            let mut expected = LineCol { line: 1, col: 1 };
            for (at, ch) in text.char_indices() {
                for byte in at..at + ch.len_utf8() {
                    assert_eq!(file.line_col(byte as u32), expected, "offset {byte}");
                }
                if ch == '\n' {
                    expected.line += 1;
                    expected.col = 1;
                } else {
                    expected.col += 1;
                }
            }
            assert_eq!(file.line_col(text.len() as u32), expected);
            assert_eq!(file.line_col(u32::MAX), expected);
        }
    }

    #[test]
    fn line_col_and_location() {
        let mut sm = SourceMap::new();
        let id = sm.add("src/main.mkt", "fn main() {\n    let x = 1;\n}\n");
        let f = sm.file(id).unwrap();
        assert_eq!(f.line_col(0), LineCol { line: 1, col: 1 });
        assert_eq!(f.line_col(16), LineCol { line: 2, col: 5 });
        assert_eq!(f.line_text(2), "    let x = 1;");
        assert_eq!(sm.location(Span::new(id, 16, 19)), "src/main.mkt:2:5");
        assert_eq!(sm.snippet(Span::new(id, 16, 19)), "let");
        assert_eq!(sm.location(Span::DUMMY), "<generated>");
    }
}
