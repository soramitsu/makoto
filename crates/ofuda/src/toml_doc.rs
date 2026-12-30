//! A TOML document with source spans, and the schema helpers shared by the manifest, policy and
//! lock parsers.
//!
//! The `toml` crate parses; this module keeps every key and value together with its byte span
//! so that each schema error can point at the offending text. Iteration follows document
//! order, never hash order.
//!
//! Spans are obtained through the `serde_spanned` protocol that `toml` implements. A value the
//! parser created implicitly (a table introduced only by a dotted key or a `[a.b]` header) has
//! no span of its own; it falls back to its key's span. The protocol's field names are private
//! to `serde_spanned`, so they are repeated here; the unit tests exercise both paths, so a
//! change of protocol is caught by `cargo test`, not silently mis-parsed.

use crate::codes;
use makoto_base::{Diagnostic, FileId, Span};
use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use std::fmt;
use std::ops::Range;

const SP_NAME: &str = "$__serde_spanned_private_Spanned";
const SP_START: &str = "$__serde_spanned_private_start";
const SP_END: &str = "$__serde_spanned_private_end";
const SP_VALUE: &str = "$__serde_spanned_private_value";
const SP_FIELDS: &[&str] = &[SP_START, SP_END, SP_VALUE];
/// The key under which `toml` presents a date-time value as a map.
const DATETIME_KEY: &str = "$__toml_private_datetime";

/// A TOML value. Floats and date-times are kept only so that they can be reported.
#[derive(Clone, Debug)]
pub(crate) enum Value {
    String(String),
    Integer(i64),
    Float,
    Boolean(bool),
    Datetime,
    Array(Vec<Item>),
    Table(Vec<Entry>),
}

impl Value {
    pub(crate) fn type_name(&self) -> &'static str {
        match self {
            Value::String(_) => "a string",
            Value::Integer(_) => "an integer",
            Value::Float => "a float",
            Value::Boolean(_) => "a Boolean",
            Value::Datetime => "a date-time",
            Value::Array(_) => "an array",
            Value::Table(_) => "a table",
        }
    }
}

/// A value and its span, if the parser recorded one.
#[derive(Clone, Debug)]
pub(crate) struct Item {
    pub value: Value,
    pub span: Option<Range<usize>>,
}

/// One key of a table, in document order.
#[derive(Clone, Debug)]
pub(crate) struct Entry {
    pub key: String,
    pub key_span: Option<Range<usize>>,
    pub item: Item,
}

impl Entry {
    /// The span to report for the value: the value's own, else the key's.
    pub(crate) fn value_range(&self) -> Option<Range<usize>> {
        self.item.span.clone().or_else(|| self.key_span.clone())
    }
}

impl<'de> Deserialize<'de> for Value {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        d.deserialize_any(ItemVisitor).map(|item| item.value)
    }
}

impl<'de> Deserialize<'de> for Item {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        d.deserialize_struct(SP_NAME, SP_FIELDS, ItemVisitor)
    }
}

/// A key and its span.
struct Key {
    name: String,
    span: Option<Range<usize>>,
}

impl<'de> Deserialize<'de> for Key {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        d.deserialize_struct(SP_NAME, SP_FIELDS, KeyVisitor)
    }
}

struct KeyVisitor;

impl<'de> Visitor<'de> for KeyVisitor {
    type Value = Key;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a TOML key")
    }

    fn visit_str<E: de::Error>(self, v: &str) -> Result<Key, E> {
        Ok(Key { name: v.to_string(), span: None })
    }

    fn visit_string<E: de::Error>(self, v: String) -> Result<Key, E> {
        Ok(Key { name: v, span: None })
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Key, A::Error> {
        let (start, end) = spanned_bounds(&mut map)?;
        let name: String = map.next_value()?;
        Ok(Key { name, span: Some(start..end) })
    }
}

/// Read the start and end of the `serde_spanned` protocol and position `map` on the value.
fn spanned_bounds<'de, A: MapAccess<'de>>(map: &mut A) -> Result<(usize, usize), A::Error> {
    expect_key(map, SP_START)?;
    let start: usize = map.next_value()?;
    expect_key(map, SP_END)?;
    let end: usize = map.next_value()?;
    expect_key(map, SP_VALUE)?;
    Ok((start, end))
}

fn expect_key<'de, A: MapAccess<'de>>(map: &mut A, want: &str) -> Result<(), A::Error> {
    match map.next_key::<String>()? {
        Some(k) if k == want => Ok(()),
        _ => Err(de::Error::custom("internal: unexpected span protocol")),
    }
}

struct ItemVisitor;

impl ItemVisitor {
    fn plain(value: Value) -> Item {
        Item { value, span: None }
    }
}

impl<'de> Visitor<'de> for ItemVisitor {
    type Value = Item;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a TOML value")
    }

    fn visit_bool<E: de::Error>(self, v: bool) -> Result<Item, E> {
        Ok(Self::plain(Value::Boolean(v)))
    }

    fn visit_i64<E: de::Error>(self, v: i64) -> Result<Item, E> {
        Ok(Self::plain(Value::Integer(v)))
    }

    fn visit_u64<E: de::Error>(self, v: u64) -> Result<Item, E> {
        match i64::try_from(v) {
            Ok(v) => Ok(Self::plain(Value::Integer(v))),
            Err(_) => Err(E::custom("integer out of the signed 64-bit range")),
        }
    }

    fn visit_f64<E: de::Error>(self, _: f64) -> Result<Item, E> {
        Ok(Self::plain(Value::Float))
    }

    fn visit_str<E: de::Error>(self, v: &str) -> Result<Item, E> {
        Ok(Self::plain(Value::String(v.to_string())))
    }

    fn visit_string<E: de::Error>(self, v: String) -> Result<Item, E> {
        Ok(Self::plain(Value::String(v)))
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Item, A::Error> {
        let mut items = Vec::new();
        while let Some(item) = seq.next_element::<Item>()? {
            items.push(item);
        }
        Ok(Self::plain(Value::Array(items)))
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Item, A::Error> {
        let Some(first) = map.next_key::<Key>()? else {
            return Ok(Self::plain(Value::Table(Vec::new())));
        };
        if first.span.is_none() && first.name == SP_START {
            // The serde_spanned protocol: start, end, then the value itself.
            let start: usize = map.next_value()?;
            expect_key(&mut map, SP_END)?;
            let end: usize = map.next_value()?;
            expect_key(&mut map, SP_VALUE)?;
            let value: Value = map.next_value()?;
            return Ok(Item { value, span: Some(start..end) });
        }
        if first.span.is_none() && first.name == DATETIME_KEY {
            let _: de::IgnoredAny = map.next_value()?;
            return Ok(Self::plain(Value::Datetime));
        }
        let mut entries = Vec::new();
        let item: Item = map.next_value()?;
        entries.push(Entry { key: first.name, key_span: first.span, item });
        while let Some(key) = map.next_key::<Key>()? {
            let item: Item = map.next_value()?;
            entries.push(Entry { key: key.name, key_span: key.span, item });
        }
        Ok(Self::plain(Value::Table(entries)))
    }
}

/// Parse a whole document; its root table's entries in document order.
pub(crate) fn parse(text: &str, file: FileId, what: &str) -> Result<Vec<Entry>, Diagnostic> {
    match toml::from_str::<Item>(text) {
        Ok(Item { value: Value::Table(entries), .. }) => Ok(entries),
        Ok(_) => Err(Diagnostic::error(
            codes::TOML_SYNTAX,
            Span::new(file, 0, 0),
            format!("{what} is not a TOML table"),
        )),
        Err(e) => {
            let span = e.span().map(|r| to_span(file, &r)).unwrap_or(Span::new(file, 0, 0));
            let msg = e.message().trim().to_string();
            Err(Diagnostic::error(codes::TOML_SYNTAX, span, format!("{what} is not valid TOML: {msg}")))
        }
    }
}

pub(crate) fn to_span(file: FileId, r: &Range<usize>) -> Span {
    let clamp = |x: usize| u32::try_from(x).unwrap_or(u32::MAX);
    Span::new(file, clamp(r.start), clamp(r.end))
}

/// A string element of an array and its span.
pub(crate) type SpannedStr<'a> = (&'a str, Option<Range<usize>>);

/// Error collection with the file the spans refer to.
pub(crate) struct Cx {
    pub file: FileId,
    pub errors: Vec<Diagnostic>,
}

impl Cx {
    pub(crate) fn new(file: FileId) -> Self {
        Cx { file, errors: Vec::new() }
    }

    pub(crate) fn span(&self, r: &Option<Range<usize>>) -> Span {
        match r {
            Some(r) => to_span(self.file, r),
            None => Span::new(self.file, 0, 0),
        }
    }

    pub(crate) fn error(&mut self, code: &str, r: &Option<Range<usize>>, msg: impl Into<String>) {
        let span = self.span(r);
        self.errors.push(Diagnostic::error(code, span, msg));
    }

    pub(crate) fn key_error(&mut self, code: &str, e: &Entry, msg: impl Into<String>) {
        let r = e.key_span.clone();
        self.error(code, &r, msg);
    }

    pub(crate) fn value_error(&mut self, code: &str, e: &Entry, msg: impl Into<String>) {
        let r = e.value_range();
        self.error(code, &r, msg);
    }

    /// Report every key not in `allowed` with `code` (unknown table or unknown key).
    pub(crate) fn check_keys(&mut self, entries: &[Entry], allowed: &[&str], code: &str, context: &str) {
        for e in entries {
            if !allowed.contains(&e.key.as_str()) {
                let msg = if code == codes::UNKNOWN_TABLE {
                    format!("unknown table `[{}]` in {context}", e.key)
                } else {
                    format!("unknown key `{}` in {context}", e.key)
                };
                self.key_error(code, e, msg);
            }
        }
    }

    /// Report a missing required key at `at` (the enclosing table's span).
    pub(crate) fn missing(&mut self, at: &Option<Range<usize>>, what: &str) {
        self.error(codes::MISSING, at, format!("missing {what}"));
    }

    fn wrong_type(&mut self, e: &Entry, context: &str, expected: &str) {
        let found = e.item.value.type_name();
        self.value_error(codes::WRONG_TYPE, e, format!("`{context}` must be {expected}, found {found}"));
    }

    pub(crate) fn table<'a>(&mut self, e: &'a Entry, context: &str) -> Option<&'a [Entry]> {
        match &e.item.value {
            Value::Table(t) => Some(t),
            _ => {
                self.wrong_type(e, context, "a table");
                None
            }
        }
    }

    pub(crate) fn string<'a>(&mut self, e: &'a Entry, context: &str) -> Option<&'a str> {
        match &e.item.value {
            Value::String(s) => Some(s),
            _ => {
                self.wrong_type(e, context, "a string");
                None
            }
        }
    }

    pub(crate) fn boolean(&mut self, e: &Entry, context: &str) -> Option<bool> {
        match &e.item.value {
            Value::Boolean(b) => Some(*b),
            _ => {
                self.wrong_type(e, context, "a Boolean");
                None
            }
        }
    }

    pub(crate) fn integer(&mut self, e: &Entry, context: &str) -> Option<i64> {
        match &e.item.value {
            Value::Integer(i) => Some(*i),
            _ => {
                self.wrong_type(e, context, "an integer");
                None
            }
        }
    }

    /// A non-negative integer that fits in `u32`.
    pub(crate) fn count(&mut self, e: &Entry, context: &str) -> Option<u32> {
        let i = self.integer(e, context)?;
        match u32::try_from(i) {
            Ok(n) => Some(n),
            Err(_) => {
                self.value_error(
                    codes::INVALID_VALUE,
                    e,
                    format!("`{context}` must be a non-negative integer below 2^32, found {i}"),
                );
                None
            }
        }
    }

    /// An array whose elements are all strings; each with its span.
    pub(crate) fn string_array<'a>(&mut self, e: &'a Entry, context: &str) -> Option<Vec<SpannedStr<'a>>> {
        let Value::Array(items) = &e.item.value else {
            self.wrong_type(e, context, "an array of strings");
            return None;
        };
        let mut out = Vec::new();
        let mut ok = true;
        for item in items {
            match &item.value {
                Value::String(s) => out.push((s.as_str(), item.span.clone().or_else(|| e.value_range()))),
                other => {
                    let r = item.span.clone().or_else(|| e.value_range());
                    let found = other.type_name();
                    self.error(
                        codes::WRONG_TYPE,
                        &r,
                        format!("`{context}` must be an array of strings, found {found} in it"),
                    );
                    ok = false;
                }
            }
        }
        ok.then_some(out)
    }
}

/// The entry for `key`, if present (TOML forbids duplicate keys, so there is at most one).
pub(crate) fn find<'a>(entries: &'a [Entry], key: &str) -> Option<&'a Entry> {
    entries.iter().find(|e| e.key == key)
}

/// Contents of a TOML basic string, without the surrounding double quotes.
pub(crate) struct Escaped<'a>(pub &'a str);

impl fmt::Display for Escaped<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut start = 0;
        for (i, b) in self.0.bytes().enumerate() {
            if !matches!(b, 0..=0x1f | 0x7f | b'"' | b'\\') {
                continue;
            }
            // All escaped bytes are ASCII, so the run ends on a character boundary.
            out.write_str(&self.0[start..i])?;
            match b {
                b'"' => out.write_str("\\\"")?,
                b'\\' => out.write_str("\\\\")?,
                0x08 => out.write_str("\\b")?,
                b'\t' => out.write_str("\\t")?,
                b'\n' => out.write_str("\\n")?,
                0x0c => out.write_str("\\f")?,
                b'\r' => out.write_str("\\r")?,
                _ => write!(out, "\\u{b:04X}")?,
            }
            start = i + 1;
        }
        out.write_str(&self.0[start..])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn doc(text: &str) -> Vec<Entry> {
        parse(text, FileId(0), "test").unwrap()
    }

    #[test]
    fn spans_of_keys_and_values() {
        let text = "[package]\nname = \"x\"\n";
        let root = doc(text);
        let pkg = find(&root, "package").unwrap();
        let Value::Table(t) = &pkg.item.value else { panic!() };
        let name = find(t, "name").unwrap();
        assert_eq!(&text[name.key_span.clone().unwrap()], "name");
        assert_eq!(&text[name.item.span.clone().unwrap()], "\"x\"");
    }

    #[test]
    fn implicit_tables_and_dotted_keys_still_parse() {
        let text = "package.name = \"x\"\n[toolchain.kernel]\nname = \"lean4\"\n";
        let root = doc(text);
        let pkg = find(&root, "package").unwrap();
        let Value::Table(t) = &pkg.item.value else { panic!() };
        let name = find(t, "name").unwrap();
        assert!(matches!(&name.item.value, Value::String(s) if s == "x"));
        assert!(pkg.value_range().is_some());
        let tc = find(&root, "toolchain").unwrap();
        let Value::Table(t) = &tc.item.value else { panic!() };
        assert!(find(t, "kernel").is_some());
    }

    #[test]
    fn floats_datetimes_arrays_inline_tables() {
        let root = doc("a = 1.5\nb = 1979-05-27\nc = [1, \"x\"]\nd = { e = true }\n[[f]]\ng = 1\n[[f]]\ng = 2\n");
        assert!(matches!(find(&root, "a").unwrap().item.value, Value::Float));
        assert!(matches!(find(&root, "b").unwrap().item.value, Value::Datetime));
        let Value::Array(c) = &find(&root, "c").unwrap().item.value else { panic!() };
        assert_eq!(c.len(), 2);
        assert!(c[1].span.is_some());
        assert!(matches!(&find(&root, "d").unwrap().item.value, Value::Table(t) if t.len() == 1));
        let Value::Array(f) = &find(&root, "f").unwrap().item.value else { panic!() };
        assert_eq!(f.len(), 2);
    }

    #[test]
    fn syntax_errors_and_duplicates() {
        assert_eq!(parse("a = ", FileId(0), "t").unwrap_err().code, codes::TOML_SYNTAX);
        assert_eq!(parse("a = 1\na = 2\n", FileId(0), "t").unwrap_err().code, codes::TOML_SYNTAX);
        assert_eq!(parse("a = 99999999999999999999\n", FileId(0), "t").unwrap_err().code, codes::TOML_SYNTAX);
    }

    #[test]
    fn quoting_round_trips() {
        for s in ["plain", "q\"uote", "back\\slash", "ctl\u{1}\u{7f}\n", "東京\u{08}\t\n\u{0C}\r🌱"] {
            let text = format!("k = \"{}\"\n", Escaped(s));
            let root = doc(&text);
            assert!(matches!(&find(&root, "k").unwrap().item.value, Value::String(v) if v == s));
        }
        assert_eq!(Escaped("é\u{1a}\u{7f}\n\t\\\"").to_string(), "é\\u001A\\u007F\\n\\t\\\\\\\"");
    }
}
