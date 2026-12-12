//! [0.2] The interpreter options of `kamotsu run` and `kamotsu test` (`kotowari/05-toolchain.md`
//! §11.3): the task scheduler seed (D-197), allocation failure injection and the world file
//! for `time`, `rand` and `env`.
//!
//! | Flag | Meaning |
//! | --- | --- |
//! | `--sched-seed S` | the seed of the interpreter's task scheduler; default 0 |
//! | `--alloc-fail-at N` | the `N`-th allocation (from 1) fails |
//! | `--alloc-fail-seed S` | allocations fail pseudo-randomly from seed `S` |
//! | `--world FILE` | the JSON world: `{"env": {...}, "args": [...], "steady_ms": [...], "unix_ms": [...], "random_hex": "..."}` |
//!
//! The two allocation flags exclude each other. The world file is read strictly: every key is
//! required, no other key is allowed, `env` maps strings to strings, `args` is a list of
//! strings, the clocks are lists of non-negative integers, and `random_hex` is an even number of
//! lower-case hexadecimal digits. A run that exhausts a sequence is `inconclusive`; that is
//! the interpreter's decision, not this reader's.
//!
//! The options describe the interpreter's environment; the interpreter (`makoto-interp`)
//! applies them. A 0.1 program has no task, no allocation and no host effect, so for it they
//! change nothing. CLI allocation numbers start at 1 and machine indices start at 0.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// How allocations fail in the interpreter.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum AllocFail {
    /// Every allocation that fits the budget succeeds.
    #[default]
    Never,
    /// `--alloc-fail-at N`: the `N`-th allocation fails (from 1).
    At(u64),
    /// `--alloc-fail-seed S`: allocations fail pseudo-randomly from seed `S`.
    Seeded(u64),
}

/// The world the interpreter's `time`, `rand` and `env` operations read (`--world FILE`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct World {
    /// The process environment, by name.
    pub env: BTreeMap<String, String>,
    /// The complete argument vector, beginning with the program name.
    pub args: Vec<String>,
    /// Successive readings of the monotonic clock, in milliseconds.
    pub steady_ms: Vec<u64>,
    /// Successive readings of the wall clock, in milliseconds since the Unix epoch.
    pub unix_ms: Vec<u64>,
    /// The bytes operating-system randomness returns, in order.
    pub random: Vec<u8>,
}

/// The interpreter options of one `run` or `test`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct InterpOptions {
    /// `--sched-seed`; default 0.
    pub sched_seed: u64,
    /// `--alloc-fail-at` or `--alloc-fail-seed`.
    pub alloc_fail: AllocFail,
    /// `--world`: the file and its contents.
    pub world: Option<(PathBuf, World)>,
}

impl InterpOptions {
    /// Whether no option was given.
    pub fn is_default(&self) -> bool {
        *self == InterpOptions::default()
    }

    /// The options as a machine-readable record for `--message-format json`.
    pub fn to_json(&self) -> serde_json::Value {
        let alloc = match self.alloc_fail {
            AllocFail::Never => serde_json::Value::Null,
            AllocFail::At(n) => serde_json::json!({ "at": n }),
            AllocFail::Seeded(s) => serde_json::json!({ "seed": s }),
        };
        serde_json::json!({
            "sched_seed": self.sched_seed,
            "alloc_fail": alloc,
            "world": self.world.as_ref().map(|(p, _)| p.display().to_string()),
        })
    }

    /// Consume one interpreter flag at the head of `args`. Returns `Ok(false)` when `flag` is
    /// not an interpreter flag, and the usage message when it is one used wrongly.
    pub fn accept<'a>(&mut self, flag: &str, args: &mut impl Iterator<Item = &'a str>, seen: &mut Vec<&'static str>) -> Result<bool, String> {
        let name: &'static str = match flag {
            "--sched-seed" => "--sched-seed",
            "--alloc-fail-at" => "--alloc-fail-at",
            "--alloc-fail-seed" => "--alloc-fail-seed",
            "--world" => "--world",
            _ => return Ok(false),
        };
        if seen.contains(&name) {
            return Err(format!("supply {name} once"));
        }
        seen.push(name);
        let value = args.next().filter(|v| !v.is_empty() && !v.starts_with("--")).ok_or_else(|| match name {
            "--world" => "--world takes a file".to_string(),
            _ => format!("{name} takes a non-negative integer"),
        })?;
        let number = || value.parse::<u64>().map_err(|_| format!("{name} takes a non-negative integer, not `{value}`"));
        match name {
            "--sched-seed" => self.sched_seed = number()?,
            "--alloc-fail-at" | "--alloc-fail-seed" => {
                if self.alloc_fail != AllocFail::Never {
                    return Err("choose one of --alloc-fail-at and --alloc-fail-seed".into());
                }
                self.alloc_fail = if name == "--alloc-fail-at" {
                    match number()? {
                        0 => return Err("--alloc-fail-at counts allocations from 1".into()),
                        n => AllocFail::At(n),
                    }
                } else {
                    AllocFail::Seeded(number()?)
                };
            }
            _ => {
                let path = PathBuf::from(value);
                let world = read_world(&path)?;
                self.world = Some((path, world));
            }
        }
        Ok(true)
    }
}

impl InterpOptions {
    /// Convert the CLI inputs once per invocation. Every test starts from the same inputs.
    pub(super) fn run_options(&self) -> Result<makoto_interp::RunOptions, String> {
        use makoto_interp::{AllocFailure, RunOptions, World};
        let alloc_failure = match self.alloc_fail {
            AllocFail::Never => AllocFailure::Never,
            AllocFail::At(n) => AllocFailure::At(n.checked_sub(1).ok_or("--alloc-fail-at counts allocations from 1")?),
            AllocFail::Seeded(s) => AllocFailure::Seed(s),
        };
        let mut world = World::default();
        if let Some((_, w)) = &self.world {
            let clock = |xs: &[u64]| xs.iter().map(|&n| i64::try_from(n).map_err(|_| "world clock reading exceeds i64::MAX")).collect::<Result<Vec<_>, _>>();
            world = World {
                env: w.env.iter().map(|(k, v)| (k.as_bytes().to_vec(), v.as_bytes().to_vec())).collect(),
                args: w.args.iter().map(|s| s.as_bytes().to_vec()).collect(),
                steady_ms: clock(&w.steady_ms)?,
                unix_ms: clock(&w.unix_ms)?,
                random: w.random.clone(),
            };
        }
        Ok(RunOptions { sched_seed: self.sched_seed, alloc_failure, world })
    }
}

/// Read a world file strictly (see the module documentation).
pub fn read_world(path: &Path) -> Result<World, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("cannot read the world file {}: {e}", path.display()))?;
    parse_world(&bytes).map_err(|e| format!("world file {}: {e}", path.display()))
}

/// Parse the bytes of a world file.
pub fn parse_world(bytes: &[u8]) -> Result<World, String> {
    use serde_json::Value;
    let value: Value = serde_json::from_slice(bytes).map_err(|e| format!("not JSON: {e}"))?;
    let Value::Object(top) = value else { return Err("expected an object".into()) };
    const KEYS: [&str; 5] = ["env", "args", "steady_ms", "unix_ms", "random_hex"];
    if let Some(k) = top.keys().find(|k| !KEYS.contains(&k.as_str())) {
        return Err(format!("unknown key `{k}`; a world has {}", KEYS.join(", ")));
    }
    if let Some(k) = KEYS.iter().find(|k| !top.contains_key(**k)) {
        return Err(format!("missing key `{k}`"));
    }
    let strings = |v: &Value, what: &str| -> Result<Vec<String>, String> {
        let Value::Array(a) = v else { return Err(format!("`{what}` is a list of strings")) };
        a.iter().map(|s| s.as_str().map(str::to_owned).ok_or_else(|| format!("`{what}` is a list of strings"))).collect()
    };
    let millis = |key: &str| -> Result<Vec<u64>, String> {
        let Value::Array(a) = &top[key] else { return Err(format!("`{key}` is a list of non-negative integers")) };
        a.iter().map(|n| n.as_u64().filter(|&v| v <= i64::MAX as u64).ok_or_else(|| format!("`{key}` is a list of non-negative i64 values"))).collect()
    };
    let Value::Object(env) = &top["env"] else { return Err("`env` maps names to strings".into()) };
    let env = env
        .iter()
        .map(|(k, v)| v.as_str().map(|v| (k.clone(), v.to_owned())).ok_or_else(|| "`env` maps names to strings".to_string()))
        .collect::<Result<BTreeMap<_, _>, _>>()?;
    let Some(hex) = top["random_hex"].as_str() else { return Err("`random_hex` is a string of hexadecimal digits".into()) };
    if hex.len() % 2 != 0 || !hex.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) {
        return Err("`random_hex` is an even number of lower-case hexadecimal digits".into());
    }
    let random = (0..hex.len()).step_by(2).map(|i| u8::from_str_radix(&hex[i..i + 2], 16).expect("checked hex")).collect();
    Ok(World { env, args: strings(&top["args"], "args")?, steady_ms: millis("steady_ms")?, unix_ms: millis("unix_ms")?, random })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn accept(args: &[&str]) -> Result<InterpOptions, String> {
        let mut o = InterpOptions::default();
        let mut seen = Vec::new();
        let mut it = args.iter().copied();
        while let Some(flag) = it.next() {
            if !o.accept(flag, &mut it, &mut seen)? {
                return Err(format!("not an interpreter flag: {flag}"));
            }
        }
        Ok(o)
    }

    #[test]
    fn flags() {
        assert!(accept(&[]).unwrap().is_default());
        assert_eq!(accept(&["--sched-seed", "7"]).unwrap().sched_seed, 7);
        assert_eq!(accept(&["--alloc-fail-at", "3"]).unwrap().alloc_fail, AllocFail::At(3));
        assert_eq!(accept(&["--alloc-fail-seed", "0"]).unwrap().alloc_fail, AllocFail::Seeded(0));
        let o = accept(&["--sched-seed", "1", "--alloc-fail-seed", "9"]).unwrap();
        assert_eq!((o.sched_seed, o.alloc_fail), (1, AllocFail::Seeded(9)));
        assert_eq!(o.to_json(), serde_json::json!({"sched_seed": 1, "alloc_fail": {"seed": 9}, "world": null}));
        for bad in [
            &["--sched-seed"][..],
            &["--sched-seed", "-1"],
            &["--sched-seed", "x"],
            &["--sched-seed", "1", "--sched-seed", "2"],
            &["--alloc-fail-at", "0"],
            &["--alloc-fail-at", "1", "--alloc-fail-seed", "2"],
            &["--world"],
            &["--world", "/nonexistent/world.json"],
        ] {
            assert!(accept(bad).is_err(), "{bad:?}");
        }
        let mut o = InterpOptions::default();
        assert_eq!(o.accept("--native", &mut std::iter::empty(), &mut Vec::new()), Ok(false));
    }

    #[test]
    fn options_are_applied_without_wrapping_indices_or_clock_readings() {
        use makoto_interp::AllocFailure;
        let mut o = accept(&["--sched-seed", "8", "--alloc-fail-at", "1"]).unwrap();
        let w = parse_world(br#"{"env":{"x":"hello"},"args":["prog"],"steady_ms":[9],"unix_ms":[3],"random_hex":"00ff"}"#).unwrap();
        o.world = Some(("w".into(), w));
        let opts = o.run_options().unwrap();
        assert_eq!(opts.sched_seed, 8);
        assert_eq!(opts.alloc_failure, AllocFailure::At(0));
        assert_eq!(opts.world.env[b"x".as_slice()], b"hello");
        assert_eq!(opts.world.args, [b"prog"]);
        assert_eq!(opts.world.steady_ms, [9]);
        assert_eq!(opts.world.unix_ms, [3]);
        assert_eq!(opts.world.random, [0, 255]);
        o.alloc_fail = AllocFail::Seeded(42);
        assert_eq!(o.run_options().unwrap().alloc_failure, AllocFailure::Seed(42));
        o.world.as_mut().unwrap().1.unix_ms = vec![u64::MAX];
        assert!(o.run_options().is_err());
    }

    #[test]
    fn world_files_are_read_strictly() {
        let good = br#"{"env":{"HOME":"/h"},"args":["a","b"],"steady_ms":[1,2],"unix_ms":[1700000000000],"random_hex":"00ff10"}"#;
        let w = parse_world(good).unwrap();
        assert_eq!(w.env["HOME"], "/h");
        assert_eq!(w.args, ["a", "b"]);
        assert_eq!((w.steady_ms, w.unix_ms), (vec![1, 2], vec![1_700_000_000_000]));
        assert_eq!(w.random, [0x00, 0xff, 0x10]);
        assert_eq!(parse_world(br#"{"env":{},"args":[],"steady_ms":[],"unix_ms":[],"random_hex":""}"#).unwrap(), World::default());
        for bad in [
            &br#"[]"#[..],
            br#"{"env":{},"args":[],"steady_ms":[],"unix_ms":[]}"#,
            br#"{"env":{},"args":[],"steady_ms":[],"unix_ms":[],"random_hex":"","seed":1}"#,
            br#"{"env":{"A":1},"args":[],"steady_ms":[],"unix_ms":[],"random_hex":""}"#,
            br#"{"env":{},"args":[1],"steady_ms":[],"unix_ms":[],"random_hex":""}"#,
            br#"{"env":{},"args":[],"steady_ms":[-1],"unix_ms":[],"random_hex":""}"#,
            br#"{"env":{},"args":[],"steady_ms":[1.5],"unix_ms":[],"random_hex":""}"#,
            br#"{"env":{},"args":[],"steady_ms":[],"unix_ms":[],"random_hex":"abc"}"#,
            br#"{"env":{},"args":[],"steady_ms":[],"unix_ms":[],"random_hex":"AB"}"#,
            br#"{"env":{},"args":[],"steady_ms":[9223372036854775808],"unix_ms":[],"random_hex":""}"#,
            b"not json",
        ] {
            assert!(parse_world(bad).is_err(), "{}", String::from_utf8_lossy(bad));
        }
    }
}
