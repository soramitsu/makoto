//! Executable oracle for one connection of examples/0.2/echo, independent of
//! both the byte counters and the implementation's frame finder. Each event
//! contains only bytes actually read or written, never a requested length.

use makoto_core::{FnId, IntTy, QName};
use makoto_interp::{Interpreter, Outcome, Value};

const BUF: usize = 4096;
const MAX_ROUNDS: usize = 1_000_000;

#[derive(Default)]
pub(super) struct Trace {
    // Received bytes minus the exact prefix already acknowledged by sends.
    pending: Vec<u8>,
    rounds: usize,
}

#[derive(Debug)]
pub(super) enum Stop {
    Eof,
    ReadError,
    WriteStopped,
    LineTooLong,
    RoundLimit,
}

impl Trace {
    pub(super) fn receive(&mut self, bytes: &[u8]) -> Result<(), &'static str> {
        if self.pending.contains(&b'\n') {
            return Err("read before draining complete lines");
        }
        if self.rounds >= MAX_ROUNDS || bytes.is_empty() || bytes.len() > BUF - self.pending.len() {
            return Err("read outside the connection limits");
        }
        self.rounds += 1;
        self.pending.extend_from_slice(bytes);
        Ok(())
    }

    // TCP may split or coalesce the server's writes. Only the prefix up to
    // the last received LF is eligible, regardless of packet boundaries.
    pub(super) fn sent(&mut self, bytes: &[u8]) -> Result<(), &'static str> {
        let ready = self.pending.iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1);
        if bytes.is_empty() || !self.pending[..ready].starts_with(bytes) {
            return Err("write differs from the next complete-line prefix");
        }
        self.pending.drain(..bytes.len());
        Ok(())
    }

    // A failed or stalled write is the only termination that can leave
    // complete lines unsent. Consuming self rules out events after close.
    pub(super) fn close(self, stop: Stop) -> Result<(), &'static str> {
        let complete = self.pending.contains(&b'\n');
        let valid = match stop {
            Stop::WriteStopped => complete,
            Stop::LineTooLong => !complete && self.pending.len() == BUF,
            Stop::RoundLimit => !complete && self.pending.len() < BUF && self.rounds == MAX_ROUNDS,
            Stop::Eof | Stop::ReadError => !complete && self.pending.len() < BUF && self.rounds < MAX_ROUNDS,
        };
        valid.then_some(()).ok_or("close reason disagrees with pending input")
    }
}

#[test]
fn split_reads_and_short_writes_follow_the_makoto_framer() {
    let pkg = kamotsu::load(&super::acceptance("net")).unwrap();
    let program = pkg.program();
    let interp = Interpreter::new(program).unwrap();
    let id = program.fns.iter().position(|f| f.name == QName::new("lines", "frame")).unwrap();
    let frame = |buf: &[u8]| {
        let data = Value::Array(buf.iter().map(|&b| Value::int(b.into(), IntTy::U8)).collect());
        let args = [data, Value::int(BUF as i128, IntTy::Usize)];
        let run = interp.run_function(FnId(id as u32), &args, &[], &mut std::io::sink()).unwrap();
        assert!(run.contracts_ok() && run.unknown.is_empty(), "{run:?}");
        let Outcome::Returned(Value::Int(k, IntTy::Usize)) = run.outcome else {
            panic!("frame did not return a length: {:?}", run.outcome)
        };
        usize::try_from(k).unwrap()
    };
    let input = b"one\n\n\0\xff\r\nunfinished";
    for split in 1..input.len() {
        let mut trace = Trace::default();
        let mut buffer = Vec::new();
        for part in [&input[..split], &input[split..]] {
            trace.receive(part).unwrap();
            buffer.extend_from_slice(part);
            while !buffer.is_empty() {
                let k = frame(&buffer);
                assert_eq!(k, buffer.iter().position(|&b| b == b'\n').map_or(0, |i| i + 1));
                if k == 0 {
                    break;
                }
                for chunk in buffer[..k].chunks(2) {
                    trace.sent(chunk).unwrap();
                }
                buffer.drain(..k);
            }
        }
        trace.close(Stop::Eof).unwrap();
    }
    let mut line = [b'a'; BUF];
    assert_eq!(frame(&line), usize::MAX);
    line[BUF - 1] = b'\n';
    assert_eq!(frame(&line), BUF);
}

#[test]
fn dropped_duplicated_reordered_and_unframed_bytes_fail() {
    for output in [b"one\n".as_slice(), b"one\none\n", b"two\none\n", b"one\ntwo\nt", b"one\ntXo\n"] {
        let mut trace = Trace::default();
        trace.receive(b"one\ntwo\ntail").unwrap();
        let result = trace.sent(output).and_then(|_| trace.close(Stop::Eof));
        assert!(result.is_err(), "accepted {output:?}");
    }
    let mut trace = Trace::default();
    trace.receive(b"one").unwrap();
    assert!(trace.sent(b"o").is_err());
    trace.receive(b"\ntwo\n").unwrap();
    trace.sent(b"one\ntwo\n").unwrap();
    trace.close(Stop::Eof).unwrap();
}

#[test]
fn write_failure_allows_only_the_exact_prefix_and_read_failure_cannot_drop_a_frame() {
    let mut trace = Trace::default();
    trace.receive(b"one\ntwo\n").unwrap();
    trace.sent(b"on").unwrap();
    assert!(trace.sent(b"on").is_err());
    assert!(trace.receive(b"again").is_err());
    trace.close(Stop::WriteStopped).unwrap();

    for stop in [Stop::Eof, Stop::ReadError, Stop::RoundLimit, Stop::LineTooLong] {
        let mut trace = Trace::default();
        trace.receive(b"one\n").unwrap();
        trace.sent(b"on").unwrap();
        assert!(trace.close(stop).is_err());
    }
    let mut trace = Trace::default();
    trace.receive(b"partial").unwrap();
    trace.close(Stop::ReadError).unwrap();
    assert!(Trace::default().close(Stop::WriteStopped).is_err());
}

#[test]
fn only_an_unterminated_full_buffer_or_exhausted_rounds_can_force_a_local_close() {
    let mut trace = Trace::default();
    trace.receive(&[b'a'; BUF]).unwrap();
    assert!(trace.receive(b"\n").is_err());
    trace.close(Stop::LineTooLong).unwrap();
    let mut trace = Trace { rounds: MAX_ROUNDS - 1, ..Trace::default() };
    trace.receive(b"last\n").unwrap();
    trace.sent(b"last\n").unwrap();
    assert!(trace.receive(b"x").is_err());
    trace.close(Stop::RoundLimit).unwrap();
}
