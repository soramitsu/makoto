//! Run the proof-admitted Windows pair fixture on every input of length zero
//! through two. With --suite, also check all ten entries against the refinement
//! report and repeat each complete input prefix with a nonempty unread suffix.

use kamotsu::{commands::Ctx, compiler, Reporter};
use makoto_interp::Interpreter;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::io::{self, Read, Write};
use std::path::Path;

const PACKAGES: [&str; 10] = [
    "transfer",
    "search",
    "divrem",
    "mask",
    "codec",
    "fill",
    "ledger",
    "octet",
    "workspace",
    "pair",
];

#[derive(Deserialize)]
struct Report {
    entries: BTreeMap<String, Entry>,
}

#[derive(Deserialize)]
struct Entry {
    core: String,
    stdout_hex: String,
    exit_status: u8,
}

struct Input<'a> {
    bytes: &'a [u8],
    reads: usize,
}

impl Read for Input<'_> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        assert_eq!(buf.len(), 1);
        self.reads += 1;
        self.bytes.read(buf)
    }
}

fn audit(name: &str, entry: &Entry, suffixes: bool, statuses: &mut Vec<u8>) {
    const FIXTURES: &str = "formal/native/windows/fixtures";
    let (directory, reads, empty_status): (_, usize, u8) = match name {
        "pair" => (FIXTURES, 2, 16),
        "octet" => (FIXTURES, 1, 77),
        "workspace" => (FIXTURES, 0, 36),
        _ => ("examples", 0, 0),
    };
    assert_eq!(entry.exit_status, empty_status, "{name}");
    if directory == FIXTURES {
        assert!(entry.stdout_hex.is_empty(), "{name}");
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(directory)
        .join(name);
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root, &reporter);
    let pkg = ctx.load().unwrap_or_else(|| panic!("load {name}"));
    let admitted = compiler::check(&ctx, &pkg).unwrap_or_else(|_| panic!("replay {name} proofs"));
    let core = admitted.program().digest().unwrap().to_string();
    assert_eq!(core, entry.core, "{name}");
    let interpreter = Interpreter::new(admitted.program()).unwrap();
    let check = |bytes: &[u8], expected: u8| {
        let mut input = Input { bytes, reads: 0 };
        let mut output = Vec::new();
        let mut error = Vec::new();
        let result = interpreter
            .run_entry_with_streams(&mut input, &mut output, &mut error)
            .unwrap();
        let run = result.run;
        assert_eq!(result.exit_status, Some(expected), "{name} {bytes:?}");
        // EOF is a read even though it does not remove a byte.
        assert_eq!(input.reads, reads, "{name} {bytes:?}");
        assert_eq!(
            input.bytes,
            &bytes[reads.min(bytes.len())..],
            "{name} {bytes:?}"
        );
        assert_eq!(output, run.output, "{name} {bytes:?}");
        let hex: String = output.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(hex, entry.stdout_hex, "{name} {bytes:?}");
        assert!(
            error.is_empty() && run.stderr.is_empty(),
            "{name} {bytes:?}"
        );
        assert!(
            run.contracts_ok() && run.stats.unknown == 0,
            "{name} {bytes:?}"
        );
        assert!(run.conformance.is_empty(), "{name} {bytes:?}");
        assert_eq!(run.dropped_records, 0, "{name} {bytes:?}");
        result.exit_status.unwrap()
    };
    let mut case = |prefix: &[u8], expected: u8| {
        let status = check(prefix, expected);
        if suffixes && prefix.len() == reads {
            check(&[prefix, &[0, 255]].concat(), expected);
        }
        if name == "pair" {
            statuses.push(status);
        }
    };
    // Preserve PairSweep.lean's ordering, including both EOF partitions.
    if name == "pair" {
        for x in 0..=u8::MAX {
            for y in 0..=u8::MAX {
                case(&[x, y], x.wrapping_sub(y));
            }
        }
        for x in 0..=u8::MAX {
            case(&[x], x.wrapping_sub(7));
        }
    } else if name == "octet" {
        for x in 0..=u8::MAX {
            case(&[x], x.wrapping_add(1));
        }
    }
    case(&[], entry.exit_status);
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let mut statuses = Vec::with_capacity(65_793);
    match args.as_slice() {
        [mode, path] if mode == "--suite" => {
            let data = std::fs::read(path).expect("read refinement report");
            let report: Report = serde_json::from_slice(&data).expect("parse refinement report");
            assert_eq!(report.entries.len(), PACKAGES.len());
            for name in PACKAGES {
                audit(name, &report.entries[name], true, &mut statuses);
            }
        }
        [core] if core != "--suite" => {
            let pair = Entry {
                core: core.clone(),
                stdout_hex: String::new(),
                exit_status: 16,
            };
            audit("pair", &pair, false, &mut statuses);
        }
        _ => panic!("expected the released pair Core digest or --suite results.json"),
    }
    assert_eq!(statuses.len(), 65_793);
    io::stdout().write_all(&statuses).unwrap();
}
