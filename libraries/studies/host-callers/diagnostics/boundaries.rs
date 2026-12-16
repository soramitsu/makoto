//! Exercise the original request builders and readers on both sides of buffer boundaries.
pub mod probe;
use makoto_core::{FnId, IntTy};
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

    fn mutate(&mut self, name: &str, args: &[Value], result: Value, index: usize) -> Value {
        self.call(name, args, Some(result)).1[index]
            .clone()
            .unwrap()
    }

    fn span(&self, start: usize, end: usize) -> Value {
        Value::Struct(
            ty(self.vm.program(), "payload::Span"),
            vec![size(start), size(end)],
        )
    }

    fn decimal(&mut self, fields: &[&str]) {
        let [kind, limbs, ascii] = fields else {
            panic!("bad decimal")
        };
        let bits = u128::from_str_radix(limbs, 16).unwrap();
        let width = kind.ends_with("128");
        let top = (if width { bits >> 64 } else { bits }) as u64;
        let first = if kind.starts_with('i') {
            Value::Int((top as i64).into(), IntTy::I64)
        } else {
            word(top)
        };
        let want = hex(ascii);
        let name = format!("itoa::format_{kind}");
        let end = want.len() + 2;
        for (offset, capacity) in [(2, end - 1), (2, end), (2, end + 3), (usize::MAX, end)] {
            let mut output = vec![0xa5; capacity];
            let mut args = vec![bytes(&output), size(offset), first.clone()];
            if width {
                args.push(word(bits as u64));
            }
            let answer = if offset == 2 && capacity >= end {
                output[offset..end].copy_from_slice(&want);
                some(size(end))
            } else {
                Value::Option(None)
            };
            assert_eq!(
                self.mutate(&name, &args, answer, 0),
                bytes(&output),
                "{name} {limbs}"
            );
        }
    }

    fn challenge(&mut self, fields: &[&str]) {
        let [r, key, body, expected] = fields else {
            panic!("expected digest input")
        };
        let body = hex(body);
        for start in [0, 7] {
            let mut original = vec![0x55; start];
            original.extend_from_slice(&body);
            let end = original.len();
            original.extend([0xaa, 0xaa]);
            self.call(
                "ed25519_dalek::challenge_range",
                &[
                    bytes(&hex(r)),
                    bytes(&hex(key)),
                    bytes(&original),
                    size(start),
                    size(end),
                ],
                Some(some(bytes(&hex(expected)))),
            );
        }
    }

    fn request(&mut self, method: &str, fields: &[&str]) {
        let [time, network, path, account, challenge, signature, digest, message, headers] = fields
        else {
            panic!("expected request")
        };
        let (mut path, mut account, challenge) = (hex(path), hex(account), hex(challenge));
        let time = word(time.parse().unwrap());
        // These bytes are deliberately invalid outside the initialized prefix.
        path.push(0xff);
        account.push(0xff);
        let mut first = vec![bytes(&hex(network)), bytes(&path), size(path.len() - 1)];
        let mut second = vec![
            bytes(&account),
            size(account.len() - 1),
            bytes(&hex(signature)),
        ];
        let prefix = if method == "GET" {
            ""
        } else {
            first.push(bytes(&hex(digest)));
            "post_"
        };
        let nonce = if method == "GET" {
            bytes(&challenge)
        } else {
            bytes(&challenge[..12])
        };
        for (name, args, expected) in [
            ("message", &mut first, hex(message)),
            ("headers", &mut second, hex(headers)),
        ] {
            args.extend([time.clone(), nonce.clone()]);
            let len = expected.len();
            let name = format!("canonical_get::{prefix}{name}");
            for capacity in [len - 1, len, len + 3] {
                let mut initial = vec![0xa5; capacity];
                for (b, out) in initial.iter_mut().zip(&expected) {
                    *b = !*out;
                }
                args.push(bytes(&initial));
                let want = if capacity < len {
                    Value::Option(None)
                } else {
                    some(size(len))
                };
                let actual = self.mutate(&name, args, want, args.len() - 1);
                args.pop();
                // A short destination may contain a partial request.
                if capacity >= len {
                    initial[..len].copy_from_slice(&expected);
                    assert_eq!(actual, bytes(&initial), "{name} size {capacity}");
                }
            }
        }
    }

    fn carrier(&mut self, fields: &[&str]) {
        let [packet, network, nonce, height, joins, spans] = fields else {
            panic!("bad packet")
        };
        let input = hex(packet);
        let binding = [
            size(input.len()),
            bytes(&hex(network)),
            bytes(&hex(nonce)),
            word(height.parse().unwrap()),
        ];
        let expected = if *spans == "-" {
            Value::Option(None)
        } else {
            let coordinates: Vec<usize> = spans.split(',').map(|x| x.parse().unwrap()).collect();
            assert_eq!(coordinates.len(), 6);
            some(Value::Struct(
                ty(self.vm.program(), "resource_names::Cut"),
                coordinates
                    .chunks_exact(2)
                    .map(|s| self.span(s[0], s[1]))
                    .collect(),
            ))
        };
        let mut full = vec![bytes(&input)];
        full.extend(binding.clone());
        self.call("resource_names::open", &full, Some(expected.clone()));
        for join in joins.split(',').map(|s| s.parse::<usize>().unwrap()) {
            let mut first = input[..join].to_vec();
            let mut tail = input[join..].to_vec();
            first.extend([0xfe, 0xff]);
            tail.push(0xfa);
            let mut args = vec![bytes(&first), bytes(&tail), size(join)];
            args.extend(binding.clone());
            self.call("resource_names::open_split", &args, Some(expected.clone()));
        }
    }

    fn world(&mut self, fields: &[&str]) {
        let [body, frame] = fields else {
            panic!("bad world")
        };
        let (body, frame) = (hex(body), hex(frame));
        for join in [0, 1, body.len() - 1, body.len()] {
            for capacity in [frame.len() - 1, frame.len() + 1] {
                let out = bytes(&vec![0xa5; capacity]);
                let success = capacity >= frame.len();
                let result = if success {
                    some(size(frame.len()))
                } else {
                    Value::Option(None)
                };
                let actual = self.mutate(
                    "resource_names::frame_world_split",
                    &[
                        bytes(&body[..join]),
                        bytes(&body[join..]),
                        size(join),
                        self.span(0, body.len()),
                        out.clone(),
                    ],
                    result,
                    4,
                );
                let mut want = frame.clone();
                want.push(0xa5);
                assert_eq!(actual, if success { bytes(&want) } else { out });
            }
        }
    }

    fn world_window(&mut self, fields: &[&str]) {
        let [data, start, end, joins, frame] = fields else {
            panic!("bad World window")
        };
        let data = hex(data);
        let (start, end) = (start.parse().unwrap(), end.parse().unwrap());
        let frame = hex(frame);
        let span = self.span(start, end);
        let valid = start <= end && end <= data.len();
        assert_eq!(valid, !frame.is_empty());
        let capacities = if valid {
            assert_eq!(&frame[40..], &data[start..end]);
            vec![frame.len() - 1, frame.len(), frame.len() + 3]
        } else {
            // The output would hold any valid window of this carrier.
            vec![40 + data.len() + 3]
        };
        for capacity in capacities {
            let mut expected = vec![0xa5; capacity];
            // A missed write must be visible even when the correct octet is 0xa5.
            for (dst, src) in expected.iter_mut().zip(&frame) {
                *dst = !src;
            }
            let out = bytes(&expected);
            let result = if valid && capacity >= frame.len() {
                expected[..frame.len()].copy_from_slice(&frame);
                some(size(frame.len()))
            } else {
                Value::Option(None)
            };
            let want = bytes(&expected);
            let actual = self.mutate(
                "resource_names::frame_world",
                &[bytes(&data), span.clone(), out.clone()],
                result.clone(),
                2,
            );
            assert_eq!(actual, want, "World {start}..{end}, capacity {capacity}");
            for join in joins.split(',').map(|x| x.parse::<usize>().unwrap()) {
                let mut first = data[..join].to_vec();
                // The first buffer has spare bytes excluded by the logical join.
                first.extend([0xfe, 0xfd]);
                let actual = self.mutate(
                    "resource_names::frame_world_split",
                    &[
                        bytes(&first),
                        bytes(&data[join..]),
                        size(join),
                        span.clone(),
                        out.clone(),
                    ],
                    result.clone(),
                    4,
                );
                assert_eq!(
                    actual, want,
                    "World {start}..{end}, join {join}, capacity {capacity}"
                );
            }
        }
    }

    fn malformed_joins(&mut self) {
        let first = b"abc";
        let tail = b"def";
        let out = bytes(&[0xa5; 48]);
        for join in [first.len() + 1, usize::MAX] {
            // Even an empty span or one entirely before the join must be refused.
            for (start, end) in [(0, 0), (1, 3), (0, 5)] {
                let actual = self.mutate(
                    "resource_names::frame_world_split",
                    &[
                        bytes(first),
                        bytes(tail),
                        size(join),
                        self.span(start, end),
                        out.clone(),
                    ],
                    Value::Option(None),
                    4,
                );
                assert_eq!(actual, out, "invalid join {join}, World {start}..{end}");
            }
        }
    }

    fn copies(&mut self) {
        let data = b"abcdefg";
        for join in 0..=data.len() {
            for (start, end, offset) in [
                (0, 0, 7),
                (0, 7, 0),
                (1, 6, 2),
                (2, 3, 4),
                (0, 7, 1),
                (3, 2, 0),
                (0, 8, 0),
                (2, 3, usize::MAX),
            ] {
                let mut want = [0xa5; 7];
                let ok = start <= end
                    && end <= data.len()
                    && offset <= want.len()
                    && end - start <= want.len() - offset;
                let args = [
                    bytes(&data[..join]),
                    bytes(&data[join..]),
                    size(join),
                    self.span(start, end),
                    bytes(&want),
                    size(offset),
                ];
                if ok {
                    want[offset..offset + end - start].copy_from_slice(&data[start..end]);
                }
                let got = self.mutate("resource_names::copy_range", &args, Value::Bool(ok), 4);
                assert_eq!(got, bytes(&want));
            }
        }
    }

    fn exhaustion(&mut self) {
        // Synthetic BLAKE3 stream with the last block of the final chunk full.
        let start = self
            .vm
            .program()
            .fns
            .iter()
            .position(|f| f.name.to_string() == "blake3::start")
            .unwrap();
        let run = self
            .vm
            .run_function(FnId(start as u32), &[], &[], &mut std::io::sink())
            .unwrap();
        checked(&run, "blake3::start");
        let Outcome::Returned(mut state) = run.outcome else {
            unreachable!()
        };
        let Value::Struct(_, fields) = &mut state else {
            unreachable!()
        };
        assert_eq!(fields.len(), 9);
        fields[4] = size(64);
        fields[5] = size(15);
        fields[6] = word((1u64 << 54) - 1);
        fields[8] = size(54);
        for (start, end) in [(0, 0), (0, 2), (1, 0), (2, 2)] {
            let want = Value::Bool(start == end);
            let args = [state.clone(), bytes(b"ab"), size(start), size(end)];
            let after = self.mutate("keyed_lookup::feed", &args, want.clone(), 0);
            assert_eq!(after, state);
            let after = self.mutate(
                "keyed_schema::absorb",
                &[state.clone(), bytes(b"ab"), self.span(start, end)],
                want,
                0,
            );
            assert_eq!(after, state);
        }
        for n in [0, 1, 8] {
            let after = self.mutate(
                "keyed_lookup::number",
                &[state.clone(), word(42), size(n)],
                Value::Bool(n == 0),
                0,
            );
            assert_eq!(after, state);
        }
        for n in [0, u32::MAX as usize] {
            let after = self.mutate(
                "keyed_schema::hash_word",
                &[state.clone(), size(n)],
                Value::Bool(false),
                0,
            );
            assert_eq!(after, state);
        }

        // With one byte left, the first byte fits. A second push must fail
        // and leave only that prefix in the local stream discarded by the caller.
        let mut last = state.clone();
        let Value::Struct(_, fields) = &mut last else {
            unreachable!()
        };
        fields[4] = size(63);
        let Value::Struct(_, fields) = &mut state else {
            unreachable!()
        };
        let Value::Array(block) = &mut fields[3] else {
            unreachable!()
        };
        block[15] = Value::Int(i128::from(b'a') << 24, IntTy::U32);
        for end in [1, 2] {
            let ok = Value::Bool(end == 1);
            let args = [last.clone(), bytes(b"ab"), size(0), size(end)];
            assert_eq!(
                self.mutate("keyed_lookup::feed", &args, ok.clone(), 0),
                state
            );
            let args = [last.clone(), bytes(b"ab"), self.span(0, end)];
            assert_eq!(
                self.mutate("keyed_schema::absorb", &args, ok.clone(), 0),
                state
            );
            // 0x6261 also begins with 'a' in little-endian order.
            let args = [last.clone(), word(0x6261), size(end)];
            assert_eq!(self.mutate("keyed_lookup::number", &args, ok, 0), state);
        }
        let args = [last, size(0x64636261)];
        assert_eq!(
            self.mutate("keyed_schema::hash_word", &args, Value::Bool(false), 0),
            state
        );
    }
}

fn main() {
    let (mut program, peer) = probe::load();
    let mut modules = vec!["ed25519_dalek"];
    if !peer {
        modules.extend(["resource_names", "canonical_get", "itoa"]);
    }
    let vm = probe::run_examples(
        &mut program,
        &modules,
        if peer { (5, 12) } else { (13, 42) },
    );
    let mut probe = Probe {
        vm: &vm,
        totals: Default::default(),
    };
    probe.exhaustion();
    if !peer {
        probe.copies();
        probe.malformed_joins();
    }
    for line in std::io::stdin().lines().map(Result::unwrap) {
        let fields: Vec<_> = line.split_whitespace().collect();
        let (&kind, args) = fields.split_first().unwrap();
        match kind {
            "decimal" if !peer => probe.decimal(args),
            "challenge" => probe.challenge(args),
            "GET" | "POST" if !peer => probe.request(kind, args),
            "packet" if !peer => probe.carrier(args),
            "world" if !peer => probe.world(args),
            "window" if !peer => probe.world_window(args),
            _ => panic!("unexpected case {kind}"),
        }
    }
    for (name, (calls, checks)) in probe.totals {
        println!("{name} matched {calls} calls ({checks} checks held)");
    }
}
