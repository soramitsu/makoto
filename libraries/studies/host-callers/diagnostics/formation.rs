//! Compare the peer genesis readers and complete initial epoch frames.
pub mod probe;
use makoto_core::FnId;
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{bytes, checked, hex, size, ty, word};

fn some(v: Value) -> Value {
    Value::Option(Some(Box::new(v)))
}
struct Probe<'a> {
    vm: &'a Interpreter<'a>,
    totals: std::collections::BTreeMap<String, (usize, u64)>,
}

impl Probe<'_> {
    fn call(
        &mut self,
        name: &str,
        args: &[Value],
        expected: Option<Value>,
    ) -> (Value, Vec<Option<Value>>) {
        let i = self
            .vm
            .program()
            .fns
            .iter()
            .position(|f| f.name.to_string() == name)
            .unwrap_or_else(|| panic!("missing {name}"));
        let run = self
            .vm
            .run_function(FnId(i as u32), args, &[], &mut std::io::sink())
            .unwrap();
        let counts = self.totals.entry(name.into()).or_default();
        counts.1 += checked(&run, name);
        counts.0 += 1;
        let Outcome::Returned(v) = run.outcome else {
            unreachable!()
        };
        if let Some(result) = expected {
            assert_eq!(v, result, "{name} case {}", counts.0);
        }
        (v, run.referents)
    }
    fn shape(&self, n: &str, fields: Vec<Value>) -> Value {
        Value::Struct(ty(self.vm.program(), n), fields)
    }
    fn span(&self, a: usize, b: usize) -> Value {
        self.shape("payload::Span", vec![size(a), size(b)])
    }
    fn roster(&self, n: usize, keys: &[u8], pops: &[u8]) -> Value {
        let mut k = [0xdd; 1488];
        let mut p = [0xee; 2976];
        k[..keys.len()].copy_from_slice(keys);
        p[..pops.len()].copy_from_slice(pops);
        self.shape(
            "genesis_roster::Roster",
            vec![
                bytes(&(0..32).collect::<Vec<u8>>()),
                size(n),
                bytes(&k),
                bytes(&p),
            ],
        )
    }
    fn ordering(&mut self) {
        // The final octet alone distinguishes these strictly increasing keys.
        let mut keys = [0x50; 30 * 48];
        for i in 0..30 {
            keys[48 * i + 47] = 2 * i as u8 + 1;
        }
        for n in [0, 1, 4, 30] {
            let roster = self.roster(n, &keys[..48 * n], &[]);
            for tail in 0..=2 * n {
                let mut candidate = [0x50; 48];
                candidate[47] = tail as u8;
                let expected = if tail % 2 == 1 {
                    Value::Option(None)
                } else {
                    some(size(tail / 2))
                };
                self.call(
                    "genesis_roster::insertion_point",
                    &[roster.clone(), bytes(&candidate)],
                    Some(expected),
                );
            }
        }
        let full = self.roster(31, &keys, &[]);
        let (_, refs) = self.call(
            "genesis_roster::insert",
            &[full.clone(), bytes(&[0; 48]), bytes(&[0; 96])],
            Some(Value::Bool(false)),
        );
        assert_eq!(refs[0], Some(full));
        let duplicate = self.roster(30, &keys, &[]);
        let (_, refs) = self.call(
            "genesis_roster::insert",
            &[duplicate.clone(), bytes(&keys[..48]), bytes(&[0; 96])],
            Some(Value::Bool(false)),
        );
        assert_eq!(refs[0], Some(duplicate));
    }
    fn cursors(&mut self) {
        let cursor = ty(self.vm.program(), "genesis_fees::Cursor");
        let make = |a, b| Value::Struct(cursor, vec![size(a), size(b)]);
        let data = b".\"abc\".;";
        let past = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, usize::MAX];
        for a in past {
            for b in past {
                for pattern in [b"".as_slice(), b"ab", b"abc", b".", b"\""] {
                    let ok = data.get(a..b).is_some_and(|s| s.starts_with(pattern));
                    let (_, refs) = self.call(
                        "genesis_fees::take",
                        &[bytes(data), make(a, b), bytes(pattern)],
                        Some(Value::Bool(ok)),
                    );
                    assert_eq!(
                        refs[1],
                        Some(make(if ok { a + pattern.len() } else { a }, b))
                    );
                }
                let ok = a == 1 && (6..=8).contains(&b);
                let expected = if ok {
                    some(self.span(2, 5))
                } else {
                    Value::Option(None)
                };
                let (_, refs) = self.call(
                    "genesis_fees::string",
                    &[bytes(data), make(a, b)],
                    Some(expected),
                );
                if ok {
                    assert_eq!(refs[1], Some(make(6, b)));
                }
            }
        }
        for token in [
            b"\"\"".as_slice(),
            b"\"ab\\cd\"",
            b"\"\0\"",
            b"\"\t\"",
            b"\" \"",
            b"\"\x1f\"",
            b"\"\x7f\"",
        ] {
            let ok = token[1..token.len() - 1]
                .iter()
                .all(|&x| x >= 32 && x != 92);
            self.call(
                "genesis_fees::string",
                &[bytes(token), make(0, token.len())],
                Some(if ok {
                    some(self.span(1, token.len() - 1))
                } else {
                    Value::Option(None)
                }),
            );
        }
        for tail in [
            b"]}".as_slice(),
            b"]",
            b"]}}",
            b",]}",
            b"\"bad\"]}",
            b"\"]}",
            b"",
            b"]} ",
        ] {
            let ok = tail == b"]}";
            let input = [b"..".as_slice(), tail, b".."].concat();
            let v = if ok {
                some(self.shape("genesis_fees::Exemptions", vec![self.span(2, 2), size(0)]))
            } else {
                Value::Option(None)
            };
            self.call(
                "genesis_fees::exemptions",
                &[
                    bytes(&input),
                    self.span(2, input.len() - 2),
                    Value::Int(753, makoto_core::IntTy::U16),
                ],
                Some(v),
            );
        }
    }
    fn epoch(&mut self, args: &[&str]) {
        let [n, mode, last, keys, proofs, generation, frame, digest] = args else {
            panic!("bad epoch")
        };
        let n = n.parse().unwrap();
        let last = word(last.parse().unwrap());
        let mode = *mode == "1";
        let layout = self.shape(
            "da_manifest::DaLayout",
            vec![size(262144), size(4), size(2), size(16777216), size(1024)],
        );
        let seed = bytes(&(0..32).collect::<Vec<u8>>());
        let roster = self.roster(n, &hex(keys), &hex(proofs));
        self.call(
            "genesis_epoch::generation",
            std::slice::from_ref(&roster),
            Some(bytes(&hex(generation))),
        );
        let zero = || bytes(&[0; 32]);
        let small = |v| Value::Int(v, makoto_core::IntTy::U32);
        let amount = self.shape("quantity::Quantity", vec![bytes(&[0; 64]), small(0)]);
        let handshake = self.shape(
            "genesis_consensus::Metadata",
            vec![
                Value::Bool(mode),
                word(1),
                small(1),
                zero(),
                layout,
                zero(),
                zero(),
                word(0),
                zero(),
            ],
        );
        let election = self.shape(
            "genesis_consensus::Election",
            vec![
                seed,
                last.clone(),
                bytes(&[0; 16]),
                small(31),
                amount.clone(),
                amount,
                word(0),
                word(0),
                word(0),
                word(0),
            ],
        );
        let policy = self.shape("genesis_consensus::Initial", vec![handshake, election]);
        let expected = hex(frame);
        if n == 31 {
            for bad in [32, usize::MAX] {
                let bad_roster = self.roster(bad, &hex(keys), &hex(proofs));
                let sentinel = bytes(&[0x5a; 64]);
                let (_, refs) = self.call(
                    "genesis_epoch::encode_global",
                    &[bad_roster, policy.clone(), sentinel.clone()],
                    Some(Value::Option(None)),
                );
                assert_eq!(refs[2], Some(sentinel));
            }
        }
        let result = some(self.shape(
            "genesis_epoch::EncodedGlobal",
            vec![self.span(40, expected.len()), last.clone()],
        ));
        let (_, refs) = self.call(
            "genesis_epoch::encode_global",
            &[
                roster.clone(),
                policy.clone(),
                bytes(&vec![0; expected.len()]),
            ],
            Some(result),
        );
        assert_eq!(refs[2], Some(bytes(&expected)));
        self.call(
            "genesis_epoch::encode_global",
            &[
                roster.clone(),
                policy.clone(),
                bytes(&vec![0; expected.len() - 1]),
            ],
            Some(Value::Option(None)),
        );
        if n != 4 {
            self.call(
                "genesis_epoch::framed_digest",
                &[bytes(&expected), size(expected.len())],
                Some(some(bytes(&hex(digest)))),
            );
        }
        let global = some(self.shape(
            "genesis_epoch::GlobalEpoch",
            vec![bytes(&hex(digest)), last],
        ));
        self.call("genesis_epoch::global", &[roster, policy], Some(global));
    }
}
fn main() {
    let (mut program, peer) = probe::load();
    assert!(peer);
    let vm = probe::run_examples(
        &mut program,
        &["genesis_roster", "genesis_epoch", "genesis_fees"],
        (4, 18),
    )
    .with_limits(makoto_interp::Limits {
        // CRC contracts recurse once per payload byte, up to the 8 KiB epoch buffer.
        max_spec_depth: 8192,
        max_spec_steps: 10_000_000,
        max_steps: 300_000_000,
        ..makoto_interp::Limits::default()
    });
    let mut p = Probe {
        vm: &vm,
        totals: Default::default(),
    };
    p.ordering();
    p.cursors();
    for row in std::io::stdin().lines().map(Result::unwrap) {
        let fields: Vec<_> = row.split_whitespace().collect();
        match fields.as_slice() {
            ["pin", data, n, digest] => {
                let mut expected = hex(digest);
                let input = bytes(&hex(data));
                let n = size(n.parse().unwrap());
                for ok in [true, false] {
                    p.call(
                        "genesis_roster::pinned",
                        &[input.clone(), n.clone(), bytes(&expected)],
                        Some(Value::Bool(ok)),
                    );
                    expected[0] ^= 1;
                }
            }
            ["epoch", args @ ..] => p.epoch(args),
            _ => panic!("bad row"),
        }
    }
    for (name, (calls, checks)) in p.totals {
        println!("{name} matched {calls} calls ({checks} checks held)");
    }
}
