//! Run the proof-admitted Core of the Windows pair fixture on every input of
//! length zero through two. The compiled PE model checks the same specification.

use kamotsu::{commands::Ctx, compiler, Reporter};
use makoto_interp::Interpreter;
use std::io::{self, Read, Write};
use std::path::Path;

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

fn main() {
    let expected = std::env::args()
        .nth(1)
        .expect("expected the released Core digest");
    let root =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../formal/native/windows/fixtures/pair");
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root, &reporter);
    let pkg = ctx.load().expect("load pair");
    let admitted = compiler::check(&ctx, &pkg).expect("replay pair proofs");
    let core = admitted.program().digest().unwrap().to_string();
    assert_eq!(core, expected);
    let interpreter = Interpreter::new(admitted.program()).unwrap();
    let mut statuses = Vec::with_capacity(65_793);
    let mut check = |bytes: &[u8]| {
        let first = bytes.first().copied().unwrap_or(23);
        let second = bytes.get(1).copied().unwrap_or(7);
        let mut input = Input { bytes, reads: 0 };
        let mut output = Vec::new();
        let result = interpreter
            .run_entry_with_io(&mut input, &mut output)
            .unwrap();
        let status = result.exit_status.expect("pair must return normally");
        assert_eq!(status, first.wrapping_sub(second), "{bytes:?}");
        assert!(input.bytes.is_empty() && input.reads == 2, "{bytes:?}");
        assert!(
            output.is_empty() && result.run.output.is_empty(),
            "{bytes:?}"
        );
        assert!(
            result.run.contracts_ok() && result.run.stats.unknown == 0,
            "{bytes:?}"
        );
        assert_eq!(result.run.dropped_records, 0, "{bytes:?}");
        statuses.push(status);
    };
    // One status byte per case, in the same order as PairSweep.lean.
    for x in 0..=u8::MAX {
        for y in 0..=u8::MAX {
            check(&[x, y]);
        }
    }
    for x in 0..=u8::MAX {
        check(&[x]);
    }
    check(&[]);
    assert_eq!(statuses.len(), 65_793);
    io::stdout().write_all(&statuses).unwrap();
}
