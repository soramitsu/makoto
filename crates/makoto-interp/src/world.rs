//! [0.2] The world file (ch. 05 §11.3, D-197): the outside world of an interpreted run for
//! the `time`, `rand` and `env` effects. `fs` and `net` are refused.
//!
//! ```json
//! {"env": {"NAME": "value"}, "args": ["prog", "a"], "steady_ms": [0, 5],
//!  "unix_ms": [1700000000000], "random_hex": "00ff"}
//! ```
//!
//! `args` is the whole argument vector (`os_arg(0)` is its first entry). Each `os_steady_ms`
//! or `os_steady_ns` call takes the next steady_ms sample, converting to nanoseconds
//! for the latter. Each `os_unix_ms` call takes the next number of its sequence, and `os_unix_seconds`
//! takes the next `unix_ms` number divided by 1000 (rounded toward negative infinity).
//! `os_random` takes its bytes from `random_hex` in order. A call that finds its sequence
//! exhausted makes the run `inconclusive`. Every key is optional; the default world is
//! empty.

use std::collections::BTreeMap;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct World {
    pub env: BTreeMap<Vec<u8>, Vec<u8>>,
    pub args: Vec<Vec<u8>>,
    pub steady_ms: Vec<i64>,
    pub unix_ms: Vec<i64>,
    pub random: Vec<u8>,
}

/// How far a run has consumed the world's sequences.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Cursor {
    pub steady: usize,
    pub unix: usize,
    pub random: usize,
}

impl World {
    /// Parse a world file. The error names the offending key.
    pub fn from_json(text: &str) -> Result<World, String> {
        let v: serde_json::Value = serde_json::from_str(text).map_err(|e| format!("the world file is not JSON: {e}"))?;
        let serde_json::Value::Object(map) = v else { return Err("the world file is not a JSON object".into()) };
        let mut w = World::default();
        for (key, value) in map {
            match key.as_str() {
                "env" => {
                    let serde_json::Value::Object(env) = value else { return Err("`env` is not an object".into()) };
                    for (name, x) in env {
                        let serde_json::Value::String(s) = x else { return Err(format!("`env.{name}` is not a string")) };
                        w.env.insert(name.into_bytes(), s.into_bytes());
                    }
                }
                "args" => {
                    let serde_json::Value::Array(xs) = value else { return Err("`args` is not an array".into()) };
                    w.args.reserve(xs.len());
                    for (k, x) in xs.into_iter().enumerate() {
                        let serde_json::Value::String(s) = x else { return Err(format!("`args[{k}]` is not a string")) };
                        w.args.push(s.into_bytes());
                    }
                }
                "steady_ms" | "unix_ms" => {
                    let serde_json::Value::Array(xs) = value else { return Err(format!("`{key}` is not an array")) };
                    let mut out = Vec::with_capacity(xs.len());
                    for (k, x) in xs.iter().enumerate() {
                        match x.as_i64() {
                            Some(n) if key == "unix_ms" || n >= 0 => out.push(n),
                            _ => return Err(format!("`{key}[{k}]` is not {}", if key == "unix_ms" { "an i64" } else { "a non-negative i64" })),
                        }
                    }
                    if key == "steady_ms" {
                        w.steady_ms = out;
                    } else {
                        w.unix_ms = out;
                    }
                }
                "random_hex" => {
                    let serde_json::Value::String(s) = value else { return Err("`random_hex` is not a string".into()) };
                    w.random = decode_hex(&s).ok_or("`random_hex` is not an even-length hex string")?;
                }
                other => return Err(format!("unknown world key `{other}`")),
            }
        }
        Ok(w)
    }
}

fn decode_hex(s: &str) -> Option<Vec<u8>> {
    let b = s.as_bytes();
    if b.len() % 2 != 0 {
        return None;
    }
    let digit = |c: u8| (c as char).to_digit(16).map(|d| d as u8);
    b.chunks(2).map(|p| Some(digit(p[0])? << 4 | digit(p[1])?)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_every_key_and_refuses_bad_ones() {
        let w = World::from_json(r#"{"env":{"A":"b"},"args":["p","x"],"steady_ms":[1,2],"unix_ms":[-5],"random_hex":"00fF"}"#).unwrap();
        assert_eq!(w.env.get(b"A".as_slice()), Some(&b"b".to_vec()));
        assert_eq!(w.args, vec![b"p".to_vec(), b"x".to_vec()]);
        assert_eq!(w.steady_ms, vec![1, 2]);
        assert_eq!(w.unix_ms, vec![-5]);
        assert_eq!(w.random, vec![0, 255]);
        assert_eq!(World::from_json("{}").unwrap(), World::default());
        for bad in [r#"[]"#, r#"{"steady_ms":[-1]}"#, r#"{"random_hex":"0"}"#, r#"{"other":1}"#, r#"{"args":[1]}"#] {
            assert!(World::from_json(bad).is_err(), "{bad}");
        }
    }
}
