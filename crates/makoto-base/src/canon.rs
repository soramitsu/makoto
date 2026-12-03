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
            // Sort explicitly: the iteration order of `serde_json::Map` depends on a cargo
            // feature that another crate in the build could switch on.
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
            out.push('{');
            for (i, key) in keys.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_string(out, key);
                out.push(':');
                write_value(out, &map[key.as_str()])?;
            }
            out.push('}');
        }
    }
    Ok(())
}

fn write_string(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{08}' => out.push_str("\\b"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\u{0C}' => out.push_str("\\f"),
            '\r' => out.push_str("\\r"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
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
