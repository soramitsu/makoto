//! Exhaust the signed deployment prefix and check truncated batches at extreme counts.
pub mod probe;
use makoto_core::FnId;
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{byte, bytes, checked, size, ty, word};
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

    fn mutate(&mut self, name: &str, args: &[Value], result: Value, index: usize) -> Value {
        self.call(name, args, Some(result)).1[index]
            .clone()
            .unwrap()
    }

    fn compact_lengths(&mut self) {
        let layout = Value::Enum(ty(self.vm.program(), "payload::Layout"), 1);
        let decoded = ty(self.vm.program(), "payload::Word");
        for b in 0..=255u8 {
            let expected =
                (b < 128).then(|| Box::new(Value::Struct(decoded, vec![word(b.into()), size(1)])));
            self.call(
                "payload::read_length",
                &[bytes(&[b]), size(0), size(1), layout.clone()],
                Some(Value::Option(expected)),
            );
        }
    }

    fn deployment(&mut self, genesis: bool, tag: u8) {
        let mut network = [0; 32];
        network[31] = tag;
        let deployment = Value::Struct(
            ty(self.vm.program(), "signed_payload::Deployment"),
            vec![Value::Bool(genesis), bytes(&network)],
        );
        let init = self.call("signed_payload::start", &[deployment], None).0;
        for b in 0..=255u8 {
            let continuing = b >= 128;
            let accepted = continuing
                || if genesis {
                    b == 4
                } else {
                    b == 37 && tag & 1 == 1
                };
            let next = self.mutate(
                "signed_payload::push",
                &[init.clone(), byte(b)],
                Value::Bool(accepted),
                0,
            );

            // Check the entire verifier. Even a rejected byte is hashed once.
            let mut expected = init.clone();
            let Value::Struct(_, fields) = &mut expected else {
                unreachable!()
            };
            let Value::Struct(_, hash) = &mut fields[1] else {
                unreachable!()
            };
            let Value::Array(words) = &mut hash[1] else {
                unreachable!()
            };
            words[0] = word(b.into());
            hash[2] = word(1);
            let mut prefix = [0; 10];
            prefix[0] = b;
            fields[4] = bytes(&prefix);
            fields[5] = size(usize::from(continuing));
            fields[7] = word(if accepted && !continuing { b.into() } else { 0 });
            fields[8] = Value::Bool(!accepted);
            assert!(next == expected, "genesis={genesis} tag={tag} byte={b}");
            if !accepted {
                let retry = self.mutate(
                    "signed_payload::push",
                    &[next.clone(), byte(if genesis { 4 } else { 37 })],
                    Value::Bool(false),
                    0,
                );
                assert!(retry == next, "failed verifier changed on retry");
            }
        }
    }

    fn truncated_batches(&mut self) {
        let p = self.vm.program();
        let quantity = Value::Struct(
            ty(p, "quantity::Quantity"),
            vec![bytes(&[0; 64]), Value::Int(0, makoto_core::IntTy::U32)],
        );
        for data in [b"".as_slice(), b"\x01\x00", b"\xff"] {
            for (start, end) in [(0, data.len()), (0, usize::MAX), (usize::MAX, 0)] {
                let span = Value::Struct(ty(p, "payload::Span"), vec![size(start), size(end)]);
                for count in [0, 1, usize::MAX] {
                    let batch = Value::Struct(
                        ty(p, "transfer_input::Batch"),
                        vec![
                            bytes(&[0; 32]),
                            size(count),
                            word(u64::MAX),
                            size(count),
                            bytes(&[0; 16]),
                            quantity.clone(),
                            span.clone(),
                        ],
                    );
                    let args = [bytes(data), batch.clone()];
                    let next = self.mutate("asset_amount_isi::next", &args, Value::Option(None), 1);
                    assert_eq!(next, batch, "cursor advanced on refusal");
                    let expected = (count == 0).then(|| Box::new(word(0)));
                    self.call(
                        "asset_amount_isi::batch_gas",
                        &args,
                        Some(Value::Option(expected)),
                    );
                }
            }
        }
    }
}

fn main() {
    let (program, peer) = probe::load();
    assert!(!peer);
    let vm = Interpreter::new(&program).unwrap();
    let mut p = Probe {
        vm: &vm,
        totals: Default::default(),
    };
    p.compact_lengths();
    p.truncated_batches();
    for (genesis, tag) in [(true, 0), (false, 2), (false, 3)] {
        p.deployment(genesis, tag);
    }
    for (name, (calls, checks)) in p.totals {
        println!("{name} matched {calls} calls ({checks} checks held)");
    }
}
