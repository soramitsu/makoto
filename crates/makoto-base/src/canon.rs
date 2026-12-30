//! Makoto canonical JSON (`kotowari/05-toolchain.md` §6.1).
//!
//! The encoding is a strict subset of JSON in which every value has exactly one byte
//! representation:
//!
//! - UTF-8, no byte-order mark, no whitespace between tokens;
//! - values are objects, arrays, strings, integers, `true`, `false` and `null` — no floats;
//! - object keys are unique and sorted ascending by their UTF-8 bytes;
//! - integers match `-?(0|[1-9][0-9]*)`, lie in the signed 64-bit range, and `-0` is forbidden;
//! - strings escape `"` and `\` as `\"` and `\\`; U+0008, U+0009, U+000A, U+000C, U+000D as
//!   `\b`, `\t`, `\n`, `\f`, `\r`; every other code point below U+0020 as `\u00xx` with
//!   lower-case hex; and nothing else.
//!
//! A decoder MUST reject anything that is not in this form; [`from_canonical`] does so by
//! re-encoding what it parsed and comparing bytes.

use serde_json::Value;
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CanonError {
    /// A number that is not an integer in the signed 64-bit range.
    Number(String),
    /// The input is not valid JSON at all.
    Syntax(String),
    /// The input is valid JSON but not in canonical form.
    NotCanonical,
}

impl fmt::Display for CanonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CanonError::Number(n) => {
                write!(f, "number `{n}` is not a signed 64-bit integer; canonical JSON has no floats")
            }
            CanonError::Syntax(e) => write!(f, "invalid JSON: {e}"),
            CanonError::NotCanonical => write!(f, "JSON is not in Makoto canonical form"),
        }
    }
}

impl std::error::Error for CanonError {}

/// Encode a JSON value canonically.
pub fn to_canonical(value: &Value) -> Result<String, CanonError> {
    let mut out = String::new();
    write_value(&mut out, value)?;
    Ok(out)
}

/// Append one canonical value without allocating a second output buffer.
/// On error, leave the caller's prefix intact and discard any partial value.
pub fn append_canonical(out: &mut String, value: &Value) -> Result<(), CanonError> {
    let start = out.len();
    if let Err(error) = write_value(out, value) {
        out.truncate(start);
        return Err(error);
    }
    Ok(())
}

/// Decode canonical JSON, rejecting every non-canonical encoding.
pub fn from_canonical(text: &str) -> Result<Value, CanonError> {
    let value: Value = serde_json::from_str(text).map_err(|e| CanonError::Syntax(e.to_string()))?;
    let again = to_canonical(&value)?;
    if again.as_bytes() == text.as_bytes() {
        Ok(value)
    } else {
        Err(CanonError::NotCanonical)
    }
}

fn write_value(out: &mut String, value: &Value) -> Result<(), CanonError> {
    match value {
        Value::Null => out.push_str("null"),
        Value::Bool(true) => out.push_str("true"),
        Value::Bool(false) => out.push_str("false"),
        Value::Number(n) => match n.as_i64() {
            Some(i) => out.push_str(&i.to_string()),
            None => return Err(CanonError::Number(n.to_string())),
        },
        Value::String(s) => write_string(out, s),
        Value::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_value(out, item)?;
            }
            out.push(']');
        }
        Value::Object(map) => {
            out.push('{');
            // Maps normally use a BTreeMap. Cargo feature unification can enable
            // serde_json's insertion-ordered representation in downstream builds.
            if map.keys().is_sorted() {
                write_members(out, map)?;
            } else {
                let mut entries: Vec<_> = map.iter().collect();
                entries.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
                write_members(out, entries)?;
            }
            out.push('}');
        }
    }
    Ok(())
}

fn write_members<'a>(
    out: &mut String,
    entries: impl IntoIterator<Item = (&'a String, &'a Value)>,
) -> Result<(), CanonError> {
    for (i, (key, value)) in entries.into_iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_string(out, key);
        out.push(':');
        write_value(out, value)?;
    }
    Ok(())
}

fn write_string(out: &mut String, s: &str) {
    out.push('"');
    let mut start = 0;
    for (i, b) in s.bytes().enumerate() {
        if b >= 0x20 && b != b'"' && b != b'\\' {
            continue;
        }
        // Every escaped byte is ASCII, so both slice endpoints are UTF-8 boundaries.
        out.push_str(&s[start..i]);
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            0x08 => out.push_str("\\b"),
            b'\t' => out.push_str("\\t"),
            b'\n' => out.push_str("\\n"),
            0x0c => out.push_str("\\f"),
            b'\r' => out.push_str("\\r"),
            _ => {
                const HEX: &[u8; 16] = b"0123456789abcdef";
                out.push_str("\\u00");
                out.push(char::from(HEX[usize::from(b >> 4)]));
                out.push(char::from(HEX[usize::from(b & 15)]));
            }
        }
        start = i + 1;
    }
    out.push_str(&s[start..]);
    out.push('"');
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn sorts_keys_and_strips_whitespace() {
        let v = json!({ "b": 1, "a": [true, null, "x"], "ab": { "z": -5, "y": 0 } });
        assert_eq!(to_canonical(&v).unwrap(), r#"{"a":[true,null,"x"],"ab":{"y":0,"z":-5},"b":1}"#);
    }

    #[test]
    fn escapes_exactly() {
        let v = json!("a\"b\\c\n\t\u{01}/é\u{7f}");
        assert_eq!(to_canonical(&v).unwrap(), "\"a\\\"b\\\\c\\n\\t\\u0001/é\u{7f}\"");
    }

    #[test]
    fn sorts_utf8_keys_and_preserves_their_values() {
        let entries = [("𐀀", 1), ("é", 2), ("aa", 3), ("", 4), ("a", 5), ("\0", 6)];
        let value = Value::Object(entries.into_iter().map(|(k, v)| (k.into(), json!(v))).collect());
        assert_eq!(
            to_canonical(&value).unwrap(),
            r#"{"":4,"\u0000":6,"a":5,"aa":3,"é":2,"𐀀":1}"#
        );
    }

    #[test]
    fn escapes_adjacent_controls_between_multibyte_runs() {
        let text = "\u{1f}東京🌱\n\t\0\\\"é\u{b}\u{10}";
        let mut out = String::from("prefix");
        write_string(&mut out, text);
        assert_eq!(out, r#"prefix"\u001f東京🌱\n\t\u0000\\\"é\u000b\u0010""#);
        assert_eq!(from_canonical(&out[6..]).unwrap(), json!(text));
    }

    #[test]
    fn rejects_floats_and_big_numbers() {
        assert!(matches!(to_canonical(&json!(1.5)), Err(CanonError::Number(_))));
        assert!(matches!(to_canonical(&json!(u64::MAX)), Err(CanonError::Number(_))));
        assert!(matches!(from_canonical("1e2"), Err(CanonError::Number(_))));
        assert!(matches!(from_canonical("1.0"), Err(CanonError::Number(_))));
    }

    #[test]
    fn round_trips_canonical_input() {
        let text = r#"{"a":[1,2,{"b":"c"}],"d":-9223372036854775808}"#;
        let v = from_canonical(text).unwrap();
        assert_eq!(to_canonical(&v).unwrap(), text);
    }

    #[test]
    fn append_uses_the_same_encoding_and_rolls_back_partial_values() {
        let mut out = String::from("東京");
        let value = json!({"b": "\n", "a": [1, 2]});
        append_canonical(&mut out, &value).unwrap();
        let expected = format!("東京{}", to_canonical(&value).unwrap());
        assert_eq!(out, expected);
        let bad = json!([value, {"n": u64::MAX}]);
        assert!(matches!(append_canonical(&mut out, &bad), Err(CanonError::Number(_))));
        assert_eq!(out, expected);
    }

    #[test]
    fn rejects_non_canonical_input() {
        for bad in [
            r#"{"b":1,"a":2}"#,   // unsorted keys
            r#"{"a": 1}"#,        // whitespace
            r#"{"a":1,"a":2}"#,   // duplicate key
            r#"{"a":1}
"#,                               // trailing newline
            concat!("\"\\", "u0041\""), // needless escape of `A`
            r#""\/""#,            // needless escape
            r#"-0"#,              // negative zero
            r#"[1,2,]"#,          // not JSON
            "\u{feff}1",          // byte-order mark
        ] {
            assert!(from_canonical(bad).is_err(), "accepted {bad:?}");
        }
    }
}
