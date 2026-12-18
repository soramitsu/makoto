//! Run the production shared readers and peer routines and original cases in the linked program.
use kamotsu::{commands::Ctx, Reporter};
use makoto_core::{FnId, IntTy, Program, TypeId};
use makoto_interp::{Interpreter, Limits, Outcome, Run, Value};
use std::path::PathBuf;

fn checked(run: &Run, name: &str) -> u64 {
    assert!(
        matches!(run.outcome, Outcome::Returned(_))
            && run.contracts_ok()
            && run.conformance.is_empty()
            && run.stats.unknown == 0
            && run.stats.unexplored_ghost_branches == 0
            && run.dropped_records == 0,
        "{name}: {:?}, {:?}, {:?}, {:?}",
        run.outcome,
        run.stats,
        run.violations.first(),
        run.unknown.first()
    );
    run.stats.held
}

fn size(n: usize) -> Value {
    Value::Int(n as i128, IntTy::Usize)
}
fn word(n: u64) -> Value {
    Value::Int(n.into(), IntTy::U64)
}
fn bytes(input: &[u8]) -> Value {
    Value::Array(
        input
            .iter()
            .map(|&b| Value::Int(b.into(), IntTy::U8))
            .collect(),
    )
}
fn ty(program: &Program, name: &str) -> TypeId {
    TypeId(
        program
            .types
            .iter()
            .position(|t| t.name().to_string() == name)
            .unwrap() as u32,
    )
}
fn hex(s: &str) -> Vec<u8> {
    if s == "-" {
        return vec![];
    }
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn some(v: Value) -> Value {
    Value::Option(Some(Box::new(v)))
}
fn byte(b: u8) -> Value {
    Value::Int(b.into(), IntTy::U8)
}
fn limbs(data: &[u8]) -> Value {
    assert_eq!(data.len(), 32);
    Value::Array(
        data.chunks_exact(4)
            .rev()
            .map(|x| Value::Int(u32::from_be_bytes(x.try_into().unwrap()).into(), IntTy::U32))
            .collect(),
    )
}

#[derive(Default)]
struct Cases(std::collections::BTreeMap<String, Vec<Case>>);
struct Case {
    args: Vec<Value>,
    result: Value,
    output: Option<(usize, Value)>,
}

impl Cases {
    fn add(&mut self, name: &str, args: Vec<Value>, result: Value) {
        self.0.entry(name.into()).or_default().push(Case {
            args,
            result,
            output: None,
        });
    }
    fn write(&mut self, name: &str, args: Vec<Value>, result: Value, index: usize, after: Value) {
        self.0.entry(name.into()).or_default().push(Case {
            args,
            result,
            output: Some((index, after)),
        });
    }
    fn compare(self, vm: &Interpreter) {
        for (name, cases) in self.0 {
            let id = vm
                .program()
                .fns
                .iter()
                .position(|f| f.name.to_string() == name)
                .unwrap_or_else(|| panic!("missing {name}"));
            let mut held = 0;
            for (chunk, batch) in cases.chunks(32).enumerate() {
                let inputs: Vec<_> = batch.iter().map(|c| (c.args.clone(), vec![])).collect();
                let runs = vm.run_function_batch(FnId(id as u32), &inputs).unwrap();
                assert_eq!(runs.len(), batch.len());
                for (i, (run, case)) in runs.iter().zip(batch).enumerate() {
                    let label = format!("{name} case {}", 32 * chunk + i);
                    held += checked(run, &label);
                    assert_eq!(
                        run.outcome,
                        Outcome::Returned(case.result.clone()),
                        "{label}"
                    );
                    if let Some((index, expected)) = &case.output {
                        assert_eq!(
                            run.referents[*index].as_ref(),
                            Some(expected),
                            "{label} output"
                        );
                    }
                }
            }
            println!("{name} matched {} cases ({held} checks held)", cases.len());
        }
    }
}

fn arithmetic(cases: &mut Cases, module: &str, fields: &[&str]) {
    let values: Vec<_> = fields.iter().map(|s| hex(s)).collect();
    let [a, b, sum, difference, product] = values.as_slice() else {
        panic!("field vector")
    };
    let pair = vec![limbs(a), limbs(b)];
    let mut padded = vec![0xff];
    padded.extend(a);
    padded.push(0xff);
    cases.add(
        &format!("{module}::integer"),
        vec![bytes(&padded), size(1)],
        limbs(a),
    );
    cases.add(&format!("{module}::ge"), pair.clone(), Value::Bool(a >= b));
    for (op, value) in [("plus", sum), ("sub", difference), ("mul", product)] {
        cases.add(&format!("{module}::{op}"), pair.clone(), limbs(value));
    }
}

fn checksums(cases: &mut Cases, p: &Program, fields: &[&str]) {
    let [variant, hrp, data, tail, text] = fields else {
        panic!("checksum vector")
    };
    let variant = Value::Enum(ty(p, "bech32_checksum::Variant"), variant.parse().unwrap());
    let (hrp, data, text) = (hex(hrp), hex(data), hex(text));
    let args = |input: &[u8]| {
        vec![
            variant.clone(),
            bytes(&hrp),
            size(hrp.len()),
            bytes(input),
            size(input.len()),
        ]
    };
    cases.add(
        "bech32_checksum::digits",
        args(&data),
        some(bytes(&hex(tail))),
    );
    let mut check = |op: &str, input: &[u8], expected: &[u8], ok: bool| {
        let mut output: Vec<u8> = expected.iter().map(|b| !b).collect();
        output.extend([0x5a; 3]);
        let mut a = args(input);
        a.push(bytes(&output));
        let result = if ok {
            output[..expected.len()].copy_from_slice(expected);
            some(size(expected.len()))
        } else {
            Value::Option(None)
        };
        cases.write(op, a, result, 5, bytes(&output));
        if ok && !expected.is_empty() {
            let short = bytes(&vec![0xa5; expected.len() - 1]);
            let mut a = args(input);
            a.push(short.clone());
            cases.write(op, a, Value::Option(None), 5, short);
        }
    };
    check("bech32_checksum::encode", &data, &text, true);
    let decode = "bech32_checksum::decode";
    check(decode, &text, &data, true);
    check(decode, &text.to_ascii_uppercase(), &data, true);
    let mut damaged = text.clone();
    let last = damaged.last_mut().unwrap();
    *last = if *last == b'q' { b'p' } else { b'q' };
    check(decode, &damaged, &data, false);
    let mut mixed = text.clone();
    mixed[0] = mixed[0].to_ascii_uppercase();
    if mixed.iter().any(u8::is_ascii_lowercase) {
        check(decode, &mixed, &data, false);
    }
    let excess = vec![0u8; (1023 - hrp.len() - 7) * 5 / 8 + 1];
    if excess.len() == data.len() + 1 {
        check("bech32_checksum::encode", &excess, &[0; 1026], false);
    }
}

fn credits(cases: &mut Cases, p: &Program, kind: &str, fields: &[&str]) {
    let identity = bytes(&(0..32).collect::<Vec<_>>());
    let (module, valid, record) = if kind == "record" {
        let [k, class, seq, len, _] = fields else {
            panic!("record vector")
        };
        let header = Value::Struct(
            ty(p, "credit_record::Header"),
            vec![
                byte(k.parse().unwrap()),
                byte(class.parse().unwrap()),
                identity,
                word(seq.parse().unwrap()),
                word(len.parse().unwrap()),
            ],
        );
        ("credit_record", true, header)
    } else {
        assert_eq!(fields.len(), 26);
        let mut cells: Vec<_> = fields[1..25]
            .chunks_exact(6)
            .map(|row| Value::Array(row.iter().map(|x| word(x.parse().unwrap())).collect()))
            .collect();
        cells.push(identity);
        (
            "receive_credit",
            fields[0] == "1",
            Value::Struct(ty(p, "receive_credit::Offer"), cells),
        )
    };
    let wire = hex(fields.last().unwrap());
    cases.add(
        &format!("{module}::encode"),
        vec![record.clone()],
        if valid {
            some(bytes(&wire))
        } else {
            Value::Option(None)
        },
    );
    let mut decode = |data: &[u8], expected: Value| {
        let mut a = vec![bytes(data)];
        if kind == "offer" {
            a.push(size(data.len()));
        }
        cases.add(&format!("{module}::decode"), a, expected);
    };
    decode(
        &wire,
        if valid {
            some(record)
        } else {
            Value::Option(None)
        },
    );
    if valid {
        for i in [0, 6, 23, 31, 39, 40, wire.len() - 1] {
            let mut bad = wire.clone();
            bad[i] ^= 1;
            decode(&bad, Value::Option(None));
        }
    }
}

fn profiles(cases: &mut Cases, p: &Program) {
    let profiles = |ids: &[u8], count| {
        let mut a: Vec<_> = ids.iter().flat_map(|&x| [x; 32]).collect();
        a.resize(256, 0);
        Value::Struct(
            ty(p, "profile_identity::Profiles"),
            vec![bytes(&a), size(count)],
        )
    };
    let mut ids = vec![];
    for next in [5, 9, 7, 0, 1, 8, 6, 3, 6, 2] {
        let before = profiles(&ids, ids.len());
        let ok = match ids.binary_search(&next) {
            Ok(_) => true,
            Err(i) if ids.len() < 8 => {
                ids.insert(i, next);
                true
            }
            Err(_) => false,
        };
        cases.write(
            "profile_identity::insert",
            vec![before, bytes(&[next; 32])],
            Value::Bool(ok),
            0,
            profiles(&ids, ids.len()),
        );
    }
    for malformed in [
        profiles(&[1, 1], 2),
        profiles(&[2, 1], 2),
        profiles(&[1, 2], 1),
        profiles(&[], 9),
    ] {
        cases.write(
            "profile_identity::insert",
            vec![malformed.clone(), bytes(&[3; 32])],
            Value::Bool(false),
            0,
            malformed,
        );
    }
}

fn http(cases: &mut Cases, p: &Program) {
    let kind = ty(p, "http_field::ValueKind");
    for b in 0u8..=255 {
        let token = b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&b);
        let lower = b.to_ascii_lowercase();
        cases.add(
            "http_field::name_byte",
            vec![byte(b)],
            if token {
                some(byte(lower))
            } else {
                Value::Option(None)
            },
        );
        // A rejected last byte must leave even the first two output bytes intact.
        let before = bytes(&[0xa5; 5]);
        cases.write(
            "http_field::normalize_name",
            vec![
                bytes(&[0, b'X', b'-', b, 0]),
                size(1),
                size(4),
                before.clone(),
            ],
            if token {
                some(size(3))
            } else {
                Value::Option(None)
            },
            3,
            if token {
                bytes(&[b'x', b'-', lower, 0xa5, 0xa5])
            } else {
                before
            },
        );
        // A control byte wins over a preceding opaque byte. Bytes outside
        // the candidate value never contribute to its classification.
        for prefix in [b' ', 0xff] {
            let index = if b.is_ascii_control() && b != b'\t' {
                0
            } else if b.is_ascii() && prefix.is_ascii() {
                1
            } else {
                2
            };
            cases.add(
                "http_field::value",
                vec![bytes(&[0, prefix, b, b' ', 0]), size(1), size(4)],
                Value::Enum(kind, index),
            );
        }
    }
    // Overlapping delimiters, a partial suffix, invalid windows and the
    // caller resuming its search past the first match.
    let raw = b"x\r\n\r\n\r\ny\r\n\r";
    let mut window = |input: &[u8], start, used| {
        let found = input
            .get(start..used)
            .and_then(|s| s.windows(4).position(|w| w == b"\r\n\r\n"))
            .map(|i| Box::new(size(start + i + 4)));
        cases.add(
            "httparse::header_end",
            vec![bytes(input), size(start), size(used)],
            Value::Option(found),
        );
    };
    for start in 0..=raw.len() + 1 {
        for used in 0..=raw.len() + 1 {
            window(raw, start, used);
        }
    }
    for (start, used) in [(usize::MAX, usize::MAX), (usize::MAX, 6), (1, usize::MAX)] {
        window(raw, start, used);
    }
    // Every CR/LF string through two full delimiters, then a partial
    // and an overlapping match beyond the default spec recursion depth.
    for n in 0..=8 {
        for pattern in 0..(1 << n) {
            let data: Vec<_> = (0..n)
                .map(|i| if pattern & (1 << i) == 0 { 13 } else { 10 })
                .collect();
            window(&data, 0, n);
        }
    }
    let mut long = vec![b'A'; 1071];
    long.extend_from_slice(b"\r\n\r\n\r\n");
    window(&long, 2, long.len() - 3);
    window(&long, 2, long.len());
    for n in 0..=1000u16 {
        let raw = format!("!{n:03}!");
        let valid = (100..=999).contains(&n);
        let code = Value::Int(n.into(), IntTy::U16);
        cases.add(
            "http_status::read",
            vec![bytes(raw.as_bytes()), size(1), size(raw.len() - 1)],
            if valid {
                some(code.clone())
            } else {
                Value::Option(None)
            },
        );
        cases.add(
            "http_status::digits",
            vec![code],
            if valid {
                some(bytes(&raw.as_bytes()[1..4]))
            } else {
                Value::Option(None)
            },
        );
    }
    for n in 0..=17 {
        for x in ["0", "f", "A", "g"] {
            let raw = x.repeat(n);
            let val = if n > 16 {
                None
            } else {
                u64::from_str_radix(&raw, 16).ok()
            };
            cases.add(
                "httparse::chunk_size",
                vec![bytes(raw.as_bytes()), size(n)],
                Value::Option(val.map(|v| Box::new(word(v)))),
            );
        }
    }
    let response = |header, chunked, length| {
        some(Value::Struct(
            ty(p, "httparse::Response"),
            vec![
                Value::Int(200, IntTy::U16),
                size(header),
                Value::Bool(chunked),
                word(length),
                size(0),
                size(0),
            ],
        ))
    };
    for (fields, expected) in [
        ("Content-Length: 0", Some((false, 0))),
        (
            "Content-Length: 18446744073709551615",
            Some((false, u64::MAX)),
        ),
        ("Content-Length: 18446744073709551616", None),
        ("Transfer-Encoding: chunked", Some((true, 0))),
        ("Transfer-Encoding: chunked\r\nContent-Length: 1", None),
        ("Content-Length: 1\r\nContent-Length: 2", None),
    ] {
        let raw = format!("HTTP/1.1 200 OK\r\n{fields}\r\n\r\n");
        for end in 0..=raw.len() + 1 {
            let result = expected
                .filter(|_| end == raw.len())
                .map(|(chunked, length)| response(end, chunked, length))
                .unwrap_or(Value::Option(None));
            cases.add(
                "httparse::response",
                vec![bytes(raw.as_bytes()), size(end)],
                result,
            );
        }
    }
    // Require a digit inside the header, including beyond the default spec depth.
    for (padding, header) in [(0, 51), (461, 512), (462, 513), (1024, 1075)] {
        let mut raw = format!(
            "HTTP/1.1 200 OK\r\nX-Pad: {}\r\nContent-Length: 65536\r\n\r\n",
            "A".repeat(padding)
        )
        .into_bytes();
        assert_eq!(raw.len(), header);
        raw.resize(header + 65_536, b'x');
        cases.add(
            "httparse::response",
            vec![bytes(&raw), size(raw.len())],
            response(header, false, 65_536),
        );
    }
}

fn signatures(cases: &mut Cases, kind: &str, args: &[&str]) {
    let key = hex(args[0]);
    let mut data = hex(args[1]);
    let signature = bytes(&hex(args[2]));
    let used = size(key.len());
    let key = bytes(&key);
    if kind == "sm2" {
        assert_eq!(args.len(), 4);
        cases.add(
            "sm2_verify::identity_hash",
            vec![key.clone(), used.clone()],
            some(bytes(&hex(args[3]))),
        );
    } else {
        assert_eq!(args.len(), 3);
    }
    for valid in [true, false] {
        let mut inputs = vec![key.clone(), used.clone()];
        if kind == "sm2" {
            let mut padded = vec![0xa5];
            padded.extend(&data);
            padded.push(0x5a);
            inputs.extend([
                bytes(&padded),
                size(1),
                size(data.len() + 1),
                signature.clone(),
                size(64),
            ]);
            cases.add("sm2_verify::verify", inputs, Value::Bool(valid));
        } else {
            inputs.extend([bytes(&data), signature.clone()]);
            cases.add("secp256k1::verify_prehash", inputs, Value::Bool(valid));
        }
        data[0] ^= 1;
    }
}

fn vectors(vm: &Interpreter, peer: bool) {
    let p = vm.program();
    let mut cases = Cases::default();
    for module in ["secp256k1", "sm2_verify"] {
        cases.add(
            &format!("{module}::multiply_digit"),
            vec![Value::Int(u32::MAX.into(), IntTy::U32); 4],
            word(u64::MAX),
        );
    }
    for n in [
        0,
        1,
        9,
        10,
        99,
        100,
        369,
        753,
        999,
        1000,
        9999,
        10000,
        u16::MAX,
    ] {
        let text = match n {
            0 => "dev".into(),
            369 => "test".into(),
            753 => "sora".into(),
            _ => format!("n{n}"),
        };
        let mut out = [0xa5; 6];
        out[..text.len()].copy_from_slice(text.as_bytes());
        cases.write(
            "i105_account::sentinel",
            vec![Value::Int(n.into(), IntTy::U16), bytes(&[0xa5; 6])],
            size(text.len()),
            1,
            bytes(&out),
        );
    }
    let mut counts = [0; 8];
    for line in std::io::stdin().lines().map(Result::unwrap) {
        let fields: Vec<_> = line.split_whitespace().collect();
        let (&kind, args) = fields.split_first().unwrap();
        let index = match kind {
            "secp256k1" | "sm2_verify" => {
                arithmetic(&mut cases, kind, args);
                usize::from(kind == "sm2_verify")
            }
            "bech" => {
                checksums(&mut cases, p, args);
                2
            }
            "sm3" => {
                let [input, expected] = args else {
                    panic!("SM3 vector")
                };
                cases.add(
                    "sm3::digest",
                    vec![bytes(&hex(input))],
                    bytes(&hex(expected)),
                );
                3
            }
            "record" | "offer" if peer => {
                credits(&mut cases, p, kind, args);
                4 + usize::from(kind == "offer")
            }
            "ecdsa" | "sm2" => {
                signatures(&mut cases, kind, args);
                6 + usize::from(kind == "sm2")
            }
            _ => panic!("unexpected case {kind}"),
        };
        counts[index] += 1;
    }
    assert_eq!(
        counts,
        [
            128,
            128,
            84,
            14,
            if peer { 5 } else { 0 },
            if peer { 68 } else { 0 },
            1,
            1
        ]
    );
    if peer {
        profiles(&mut cases, p);
    } else {
        http(&mut cases, p);
    }
    cases.compare(vm);
}

fn main() {
    let mut args = std::env::args().skip(1);
    let root = PathBuf::from(args.next().unwrap());
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root.clone(), &reporter);
    let package = ctx.load().expect("load host trial");
    assert_eq!(package.inventory.tree.to_string(), args.next().unwrap());
    assert!(args.next().is_none());
    let mut program = package.program().clone();
    let peer = root.ends_with("iroha_p2p");
    let mut selected = vec![
        "sm3",
        "sm2_verify",
        "secp256k1",
        "iroha_secp256k1",
        "bech32_checksum",
        "i105_account",
    ];
    if peer {
        selected.extend([
            "profile_identity",
            "profile_bootstrap",
            "credit_session",
            "credit_record",
            "receive_credit",
            "delegation",
            "soranet_session",
        ]);
    } else {
        selected.extend(["http_status", "http_field", "httparse"]);
    }
    program
        .examples
        .retain(|ex| selected.contains(&ex.name.module.as_str()));
    let vm = Interpreter::new(&program).unwrap().with_limits(Limits {
        max_steps: 300_000_000,
        ..Limits::default()
    });
    let mut held = 0;
    let mut tests = 0;
    for (i, f) in program.fns.iter().enumerate() {
        if f.test && selected.contains(&f.name.module.as_str()) {
            let run = vm
                .run_function(FnId(i as u32), &[], &[], &mut std::io::sink())
                .unwrap();
            held += checked(&run, &f.name.to_string());
            tests += 1;
        }
    }
    let examples = vm.run_examples(&mut std::io::sink()).unwrap();
    assert!(examples.constants.ok() && examples.constants.undecided.is_empty());
    for ex in &examples.examples {
        let name = ex.name.to_string();
        assert!(
            ex.passed() && ex.stated_outcome_matches != Some(false),
            "{name}: {:?}",
            ex.checks
        );
        held += checked(ex.run.as_ref().unwrap(), &name);
    }
    assert_eq!(
        (tests, examples.examples.len()),
        if peer { (20, 68) } else { (15, 48) }
    );
    println!(
        "{tests} tests, {} examples and {held} checks held",
        examples.examples.len()
    );
    vectors(&vm, peer);
}
