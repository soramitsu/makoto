//! Input data for checked test suites only. A fresh native process per case
//! resets all three cursors. Release builds and normal runs use the real host.
use makoto_core::HostOp;
use std::collections::BTreeMap;
use std::fmt::Write;

/// The already parsed `--world` inputs, borrowed until compilation finishes.
#[derive(Clone, Copy)]
pub struct TestWorld<'a> {
    pub env: &'a BTreeMap<String, String>,
    pub args: &'a [String],
    pub steady_ms: &'a [u64],
    pub unix_ms: &'a [u64],
    pub random: &'a [u8],
}

pub(crate) fn supplied(op: HostOp) -> bool {
    use HostOp::*;
    matches!(op, Arg | EnvGet | SteadyMs | UnixMs | UnixSeconds | Random | Sleep | SleepUntil)
}

impl TestWorld<'_> {
    pub(crate) fn emit(self, out: &mut String) {
        // Never splice user strings into C. Byte arrays preserve embedded
        // zeros and the sentinel makes even an empty table valid C11.
        fn bytes(out: &mut String, data: &[u8]) {
            out.push('{');
            for b in data {
                write!(out, "{b},").unwrap();
            }
            out.push_str("0}");
        }
        fn entry(out: &mut String, s: &str) {
            out.push_str("{(const uint8_t[])");
            bytes(out, s.as_bytes());
            writeln!(out, ",{}}},", s.len()).unwrap();
        }
        for (name, seq) in [("steady", self.steady_ms), ("unix", self.unix_ms)] {
            writeln!(out, "static const int64_t mk_world_{name}[] = {{").unwrap();
            for &n in seq {
                writeln!(out, "INT64_C({n}),").unwrap();
            }
            out.push_str("0};\n");
        }
        out.push_str("static const uint8_t mk_world_random[] = ");
        bytes(out, self.random);
        out.push_str(";\ntypedef struct { const uint8_t *ptr; uint64_t len; } mk_world_bytes;\n");
        out.push_str("static const mk_world_bytes mk_world_args[] = {\n");
        for arg in self.args {
            entry(out, arg);
        }
        out.push_str("{NULL,0}};\nstatic const mk_world_bytes mk_world_env[] = {\n");
        for (name, value) in self.env {
            entry(out, name);
            entry(out, value);
        }
        out.push_str("{NULL,0}};\n");
        // The native comparison runs on the same platform as the interpreter.
        let enobufs = if cfg!(target_os = "linux") { 105 } else { 55 };
        writeln!(out, "static const int64_t mk_world_enobufs = {enobufs};").unwrap();
        let timed_out = if cfg!(target_os = "linux") { 110 } else { 60 };
        writeln!(out, "static const int64_t mk_world_etimedout = {timed_out};").unwrap();
        out.push_str(include_str!("test_world.c"));
    }
}
