//! Run the original peer cipher tests and compare all caller-visible results with reference bytes.
pub mod probe;
use makoto_core::{FnId, IntTy, Program};
use makoto_interp::{Interpreter, Limits, Outcome, Value};
use probe::{bytes, checked, hex, size};

fn u32v(n: u32) -> Value {
    Value::Int(n.into(), IntTy::U32)
}

struct Probe<'a, 'p> {
    vm: &'a Interpreter<'p>,
    calls: usize,
    held: u64,
}

impl Probe<'_, '_> {
    fn run(&mut self, name: &str, args: &[Value]) -> (Value, Vec<Option<Value>>) {
        let f = self
            .vm
            .program()
            .fns
            .iter()
            .position(|f| f.name.to_string() == name)
            .unwrap_or_else(|| panic!("missing {name}"));
        let run = self
            .vm
            .run_function(FnId(f as u32), args, &[], &mut std::io::sink())
            .unwrap();
        self.held += checked(&run, name);
        self.calls += 1;
        let Outcome::Returned(v) = run.outcome else {
            unreachable!()
        };
        (v, run.referents)
    }

    fn chacha(&mut self, fields: &[&str]) {
        let [key, tail, block, subkey, raw, accepted, result] = fields else {
            panic!("ChaCha vector")
        };
        let key = bytes(&hex(key));
        let tail = hex(tail);
        let nonce = bytes(&tail[4..]);
        let counter = u32v(u32::from_le_bytes(tail[..4].try_into().unwrap()));
        let args = [key.clone(), nonce.clone(), counter.clone()];
        assert_eq!(self.run("chacha20::block", &args).0, bytes(&hex(block)));
        assert_eq!(
            self.run("chacha20::hchacha", &[key.clone(), bytes(&tail)])
                .0,
            bytes(&hex(subkey))
        );
        let mut input = hex(raw);
        let n = input.len();
        input.extend([1, 2, 3]);
        let expected = hex(result);
        assert_eq!(expected.len(), if *accepted == "1" { n } else { 0 });
        let mut test = |source: &[u8], length: usize, capacity: usize, success: bool| {
            let mut out = vec![0xa5; capacity];
            if success {
                for (b, expected) in out.iter_mut().zip(&expected) {
                    *b = !expected;
                }
            }
            let args = [
                key.clone(),
                nonce.clone(),
                counter.clone(),
                bytes(source),
                size(length),
                bytes(&out),
            ];
            let (v, after) = self.run("chacha20::xor_prefix", &args);
            assert_eq!(v, Value::Bool(success));
            if success {
                out[..n].copy_from_slice(&expected);
            }
            assert_eq!(after[5], Some(bytes(&out)));
        };
        test(&input[..n], n, n, *accepted == "1");
        test(&input, n, n + 7, *accepted == "1");
        if n > 0 {
            test(&input, n, n - 1, false);
        }
        test(&input, n + 4, n + 7, false);
    }

    fn poly(&mut self, fields: &[&str]) {
        let [key, data, cut, prefix, tag] = fields else {
            panic!("Poly1305 vector")
        };
        let data = hex(data);
        let (start, end) = data.split_at(cut.parse().unwrap());
        let mut state = self.run("poly1305::new", &[bytes(&hex(key))]).0;
        for (part, expected) in [(start, prefix), (end, tag)] {
            let mut padded = part.to_vec();
            padded.extend([0x55, 0xaa]);
            let (ok, after) = self.run(
                "poly1305::update",
                &[state, bytes(&padded), size(part.len())],
            );
            assert_eq!(ok, Value::Bool(true));
            state = after[0].clone().unwrap();
            let (ok, after) = self.run(
                "poly1305::update",
                &[state.clone(), bytes(&padded), size(padded.len() + 1)],
            );
            assert_eq!(ok, Value::Bool(false));
            assert_eq!(after[0].as_ref(), Some(&state));
            assert_eq!(
                self.run("poly1305::finish", std::slice::from_ref(&state)).0,
                bytes(&hex(expected))
            );
        }
    }

    fn argon(&mut self, fields: &[&str]) {
        let [memory, passes, lanes, split, message, salt, digest] = fields else {
            panic!("Argon2id vector")
        };
        let memory = memory.parse::<u32>().unwrap();
        let passes = passes.parse().unwrap();
        let lanes = lanes.parse::<u32>().unwrap();
        let split = split.parse::<usize>().unwrap();
        let blocks = (memory / (4 * lanes) * (4 * lanes)) as usize;
        let expected = hex(digest);
        assert_eq!(expected.len(), 32);
        let out: Vec<u8> = expected.iter().map(|x| !x).collect();
        let right = 1024 * (blocks - split);
        for spare in [0, 1024] {
            let args = [
                bytes(&hex(message)),
                bytes(&hex(salt)),
                u32v(memory),
                u32v(passes),
                u32v(lanes),
                bytes(&vec![0x5a; 1024 * split]),
                bytes(&vec![0xa5; right + spare]),
                bytes(&out),
            ];
            let (ok, after) = self.run("argon2id::hash32", &args);
            assert_eq!(ok, Value::Bool(true));
            assert_eq!(after[7], Some(bytes(&expected)));
            let Some(Value::Array(second)) = &after[6] else {
                panic!("workspace")
            };
            let Value::Array(unused) = bytes(&vec![0xa5; spare]) else {
                unreachable!()
            };
            assert_eq!(&second[right..], unused.as_slice());
        }
    }

    fn reject_argon(&mut self) {
        let k = 1024;
        for (memory, passes, lanes, salt, first, second) in [
            (7, 1, 1, 8, 4 * k, 4 * k),
            (8, 0, 1, 8, 4 * k, 4 * k),
            (8, 1, 0, 8, 4 * k, 4 * k),
            (8, 1, 1, 7, 4 * k, 4 * k),
            (8, 1, 1, 8, 4 * k + 1, 4 * k),
            (8, 1, 1, 8, 4 * k, 4 * k + 1),
            (8, 1, 1, 8, 4 * k, 3 * k),
            (16, 1, 2, 8, 7 * k, 8 * k),
            (15, 1, 1, 8, 4 * k, 7 * k),
            (u32::MAX, 1, 1, 8, 4 * k, 4 * k),
            (u32::MAX, 1, 0x1000000, 8, 4 * k, 4 * k),
        ] {
            let args = [
                bytes(b"test"),
                bytes(&vec![1; salt]),
                u32v(memory),
                u32v(passes),
                u32v(lanes),
                bytes(&vec![77; first]),
                bytes(&vec![66; second]),
                bytes(&[55; 32]),
            ];
            let (ok, after) = self.run("argon2id::hash32", &args);
            assert_eq!(ok, Value::Bool(false));
            for i in 5..=7 {
                assert_eq!(
                    after[i].as_ref(),
                    Some(&args[i]),
                    "changed buffer {i} on refusal"
                );
            }
        }
    }
}

fn peer_scratch(program: &Program) {
    // A one-byte credit record leaves 524,303 bytes for each suffix check to visit.
    let limits = Limits {
        max_spec_steps: 10_000_000,
        ..Limits::default()
    };
    let vm = Interpreter::new(program).unwrap().with_limits(limits);
    let mut probe = Probe {
        vm: &vm,
        calls: 0,
        held: 0,
    };
    let mut expected = vec![0; 524_304];
    let args = [
        bytes(&[0; 32]),
        bytes(&[0; 12]),
        u32v(1),
        bytes(&[0]),
        size(1),
        bytes(&expected),
    ];
    let (ok, after) = probe.run("chacha20::xor_prefix", &args);
    assert_eq!(ok, Value::Bool(true));
    expected[0] = 0x9f; // ciphers.py chacha(bytes(32), b"\x01" + bytes(15))[0]
    assert!(after[5] == Some(bytes(&expected)), "peer output or suffix");
    println!(
        "peer scratch ({} spec steps) matched {} case ({} checks held)",
        limits.max_spec_steps, probe.calls, probe.held
    );
}

fn main() {
    let (mut program, peer) = probe::load();
    assert!(peer);
    let selected = ["chacha20", "poly1305", "argon2id"];
    let vm = probe::run_examples(&mut program, &selected, (5, 14));
    let mut probe = Probe {
        vm: &vm,
        calls: 0,
        held: 0,
    };
    let mut counts = [0; 3];
    for line in std::io::stdin().lines().map(Result::unwrap) {
        let fields: Vec<_> = line.split_whitespace().collect();
        let (&kind, args) = fields.split_first().unwrap();
        match kind {
            "chacha" => {
                probe.chacha(args);
                counts[0] += 1;
            }
            "poly" => {
                probe.poly(args);
                counts[1] += 1;
            }
            "argon" => {
                probe.argon(args);
                counts[2] += 1;
            }
            _ => panic!("unknown case"),
        }
    }
    assert_eq!(counts, [30, 150, 5]);
    probe.reject_argon();
    println!(
        "{} calls matched with {} checks held",
        probe.calls, probe.held
    );
    println!(
        "{} ChaCha20 and HChaCha20 cases, {} multipart Poly1305 messages, {} Argon2id digests with exact and spare capacity and 11 Argon2id refusals",
        counts[0], counts[1], counts[2]
    );
    peer_scratch(&program);
}
