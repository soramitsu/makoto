//! Check linked stream boundaries, hash trees, fixed-width encodings and original test cases.
pub mod probe;
use makoto_core::FnId;
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{byte, bytes, checked, hex, size, ty, word};
use std::collections::BTreeMap;

fn some(v: Value) -> Value {
    Value::Option(Some(Box::new(v)))
}
struct Probe<'a> {
    vm: &'a Interpreter<'a>,
    totals: BTreeMap<String, (usize, u64)>,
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

    // Cross-check CCM length fields against the standard big-endian byte
    // conversion. A sentinel catches writes beyond a two- or six-byte field.
    fn ccm_lengths(&mut self) {
        for n in [
            0,
            1,
            255,
            256,
            0xfefe,
            0xfeff,
            0xff00,
            0xff01,
            0xffff_ffff,
            0x1_0000_0000,
            0x0123_4567_89ab_cdef,
            u64::MAX,
        ] {
            let mut prefix = [0x3c; 10];
            let blank = bytes(&prefix);
            let count = if n < 0xff00 {
                prefix[..2].copy_from_slice(&(n as u16).to_be_bytes());
                2
            } else if n <= u32::MAX.into() {
                prefix[..2].copy_from_slice(&[0xff, 0xfe]);
                prefix[2..6].copy_from_slice(&(n as u32).to_be_bytes());
                6
            } else {
                prefix[..2].fill(0xff);
                prefix[2..].copy_from_slice(&n.to_be_bytes());
                10
            };
            let out = self.mutate("sm4_ccm::aad_prefix", &[word(n), blank], size(count), 1);
            assert_eq!(out, bytes(&prefix), "AAD length {n}");
        }
        // For every supported nonce, exercise the last representable
        // payload and, when it fits a word, the first oversized payload.
        for nonce in 7..=13 {
            let last = usize::MAX >> (8 * (nonce - 7));
            assert!(self.ccm(nonce, last, 16).is_some());
            if let Some(next) = last.checked_add(1) {
                assert!(self.ccm(nonce, next, 16).is_none());
            }
        }
        for (nonce, tag) in [
            (6, 16),
            (14, 16),
            (13, 0),
            (13, 2),
            (13, 5),
            (13, 15),
            (13, 17),
            (13, 18),
        ] {
            assert!(self.ccm(nonce, 0, tag).is_none());
        }
        for tag in (4..=16).step_by(2) {
            let cipher = self.ccm(13, 0, tag).expect("valid CCM parameters");
            self.tags("sm4_ccm::verify_tag", Some(cipher), tag);
        }
        self.tags("sm4_gcm::verify_tag", None, 16);
    }

    fn ccm(&mut self, nonce: usize, length: usize, tag: usize) -> Option<Box<Value>> {
        let args = [
            bytes(&[0; 16]),
            bytes(&[1; 13]),
            size(nonce),
            size(0),
            size(length),
            size(tag),
        ];
        let Value::Option(result) = self.call("sm4_ccm::start", &args, None).0 else {
            panic!("CCM start returned a non-option");
        };
        result
    }

    fn tags(&mut self, name: &str, cipher: Option<Box<Value>>, width: usize) {
        let full = *b"0123456789abcdef";
        let mut wire = vec![0x55];
        wire.extend_from_slice(&full[..width]);
        wire.push(0xaa);
        let mut verify = |wire: &[u8], offset: usize, expected| {
            let mut args: Vec<_> = cipher.iter().map(|v| (**v).clone()).collect();
            args.extend([bytes(&full), bytes(wire), size(offset)]);
            self.call(name, &args, Some(Value::Bool(expected)));
        };
        verify(&wire, 1, true);
        verify(&wire[..width + 1], 1, true);
        verify(&wire[..width], 1, false);
        verify(&wire, usize::MAX, false);
        for pos in 1..=width {
            for mask in [1, 0x80] {
                wire[pos] ^= mask;
                verify(&wire, 1, false);
                wire[pos] ^= mask;
            }
        }
        // Identical differences at both ends cancel in an XOR fold.
        wire[1] ^= 0x80;
        wire[width] ^= 0x80;
        verify(&wire, 1, false);
    }

    fn digest(&mut self, fields: &[&str]) {
        let [tag, rate, data, expected] = fields else {
            panic!("bad digest case")
        };
        let tag = tag.parse().unwrap();
        let alg = Value::Enum(ty(self.vm.program(), "sha3::Algorithm"), tag);
        let rate = rate.parse::<usize>().unwrap();
        let (input, output) = (hex(data), hex(expected));
        let blank = bytes(&output.iter().map(|b| !b).collect::<Vec<_>>());
        let yes = Value::Bool(true);
        let direct = self.mutate(
            "sha3::digest",
            &[alg.clone(), bytes(&input), blank.clone()],
            yes.clone(),
            2,
        );
        assert_eq!(direct, bytes(&output));
        let mut state = self.call("sha3::new", &[alg], None).0;
        let mut data = vec![0x55];
        data.extend_from_slice(&input);
        data.push(0xcc);
        let end = input.len() + 1;
        let first = rate.min(end);
        for (start, stop) in [(1, first), (first, first), (first, end)] {
            state = self.mutate(
                "sha3::update_range",
                &[state, bytes(&data), size(start), size(stop)],
                yes.clone(),
                0,
            );
        }
        let unchanged = self.mutate(
            "sha3::update_range",
            &[state.clone(), bytes(&data), size(1), size(data.len() + 1)],
            Value::Bool(false),
            0,
        );
        assert_eq!(unchanged, state);
        let complete = self.mutate("sha3::finalize", &[state.clone(), blank], yes, 1);
        assert_eq!(complete, direct);
        let stream = self.call("sha3::reader", &[state.clone()], None).0;
        if tag < 5 {
            assert_eq!(stream, Value::Option(None));
            for n in [output.len() - 1, output.len() + 1] {
                let sentinel = bytes(&vec![0xab; n]);
                assert_eq!(
                    self.mutate(
                        "sha3::finalize",
                        &[state.clone(), sentinel.clone()],
                        Value::Bool(false),
                        1
                    ),
                    sentinel
                );
            }
        } else {
            let Value::Option(Some(current)) = stream else {
                panic!("missing SHAKE reader")
            };
            let mut current = *current;
            let mut at = 0;
            // Leave the cursor exactly at a rate boundary, then read again.
            for n in [rate - 1, 1, 0, 1, rate] {
                let expected = &output[at..at + n];
                let blank = bytes(&expected.iter().map(|b| !b).collect::<Vec<_>>());
                let (_, mut refs) = self.call("sha3::read", &[current, blank], Some(Value::Unit));
                current = refs[0].take().unwrap();
                assert_eq!(refs[1], Some(bytes(expected)));
                at += n;
            }
            assert_eq!(at, output.len());
        }
    }

    fn keccak(&mut self, fields: &[&str], next_round: &mut BTreeMap<Vec<u8>, usize>) {
        fn lanes(data: &[u8]) -> Value {
            assert_eq!(data.len(), 200, "expected 25 Keccak lanes");
            Value::Array(
                data.chunks_exact(8)
                    .map(|b| word(u64::from_le_bytes(b.try_into().unwrap())))
                    .collect(),
            )
        }
        let [rounds, input, result] = fields else {
            panic!("bad permutation")
        };
        let rounds = rounds.parse::<usize>().unwrap();
        let input = hex(input);
        let state = lanes(&input);
        let expected = lanes(&hex(result));
        let next = next_round.entry(input).or_default();
        assert_eq!(rounds, *next, "missing or duplicate Keccak round count");
        *next += 1;
        let got = self.mutate(
            "keccak::p1600",
            &[state.clone(), size(rounds)],
            Value::Bool(true),
            0,
        );
        assert_eq!(got, expected);
        if rounds == 24 {
            assert_eq!(
                self.mutate("keccak::f1600", &[state.clone()], Value::Unit, 0),
                got
            );
            for n in [25, usize::MAX] {
                assert_eq!(
                    self.mutate(
                        "keccak::p1600",
                        &[state.clone(), size(n)],
                        Value::Bool(false),
                        0
                    ),
                    state
                );
            }
        }
    }

    fn hashes(&mut self, tree: Value, fields: &[&str]) -> Value {
        let [raw, digest, root] = fields else {
            panic!("bad Merkle case")
        };
        let raw = hex(raw);
        let digest = bytes(&hex(digest));
        let mut scratch = vec![0u8; 7];
        scratch.extend_from_slice(&raw);
        scratch.push(0xff);
        self.call(
            "iroha_hash::hash_bytes",
            &[bytes(&raw)],
            Some(digest.clone()),
        );
        for (at, n, want) in [
            (7, raw.len(), some(digest.clone())),
            (7, raw.len() + 2, Value::Option(None)),
            (usize::MAX, 1, Value::Option(None)),
        ] {
            self.call(
                "iroha_hash::hash_range",
                &[bytes(&scratch), size(at), size(n)],
                Some(want),
            );
        }
        let unchanged = self.mutate(
            "iroha_merkle::append",
            &[tree.clone(), bytes(&[0; 32])],
            Value::Bool(false),
            0,
        );
        assert_eq!(unchanged, tree);
        let tree = self.mutate(
            "iroha_merkle::append",
            &[tree, digest],
            Value::Bool(true),
            0,
        );
        self.call(
            "iroha_merkle::root",
            std::slice::from_ref(&tree),
            Some(some(bytes(&hex(root)))),
        );
        tree
    }

    fn hex(&mut self) {
        let raw: Vec<u8> = (0..=255).collect();
        let lc = ty(self.vm.program(), "hex::LetterCase");
        let error = ty(self.vm.program(), "hex::DecodeError");
        let kind = ty(self.vm.program(), "hex::ErrorKind");
        let err = |tag, i| some(Value::Struct(error, vec![Value::Enum(kind, tag), size(i)]));
        for tag in 0..=1 {
            let alphabet = if tag == 0 {
                b"0123456789abcdef"
            } else {
                b"0123456789ABCDEF"
            };
            let encoded: Vec<u8> = raw
                .iter()
                .flat_map(|&x| [alphabet[(x / 16) as usize], alphabet[(x % 16) as usize]])
                .collect();
            let case = Value::Enum(lc, tag);
            for n in [511, 512, 513] {
                let sentinel = bytes(&vec![0xa5; n]);
                let after = self.mutate(
                    "hex::encode",
                    &[bytes(&raw), sentinel.clone(), case.clone()],
                    Value::Bool(n == 512),
                    1,
                );
                assert_eq!(after, if n == 512 { bytes(&encoded) } else { sentinel });
            }
            assert_eq!(
                self.mutate(
                    "hex::decode",
                    &[bytes(&encoded), bytes(&vec![0; 256])],
                    Value::Option(None),
                    1
                ),
                bytes(&raw)
            );
        }
        for x in 0..=255u8 {
            for i in [2, 3] {
                let mut input = *b"aB00CD";
                input[i] = x;
                let mut out = [0xab, 0xee, 0xee];
                let result = if x.is_ascii_hexdigit() {
                    out[1] =
                        u8::from_str_radix(std::str::from_utf8(&input[2..4]).unwrap(), 16).unwrap();
                    out[2] = 0xcd;
                    Value::Option(None)
                } else {
                    err(2, i)
                };
                let got = self.mutate(
                    "hex::decode",
                    &[bytes(&input), bytes(&[0xee; 3])],
                    result,
                    1,
                );
                assert_eq!(got, bytes(&out));
            }
        }
        for n in [1, 2, 3, 5, 6] {
            let sentinel = bytes(&[9; 2]);
            let got = self.mutate(
                "hex::decode",
                &[bytes(&vec![0; n]), sentinel.clone()],
                err(if n % 2 == 1 { 0 } else { 1 }, n),
                1,
            );
            assert_eq!(got, sentinel);
        }
    }

    fn kem(&mut self, fields: &[&str]) {
        let [tag, public, expanded, low_hash, high_hash] = fields else {
            panic!("bad KEM format case")
        };
        let (pk, sk) = (hex(public), hex(expanded));
        let id = tag.parse::<u8>().unwrap();
        let mut check = |name: &str, input: &[u8], used: usize, valid| {
            self.call(
                name,
                &[byte(id), bytes(input), size(used)],
                Some(Value::Bool(valid)),
            );
        };
        let ct_len = [768, 1088, 1568][id as usize];
        for (name, input) in [
            ("soranet_kem::public_key", &pk),
            ("soranet_kem::secret_key", &sk),
            ("soranet_kem::ciphertext", &vec![0x6b; ct_len]),
        ] {
            for used in [0, input.len() - 1, input.len(), input.len() + 1, usize::MAX] {
                check(name, input, used, used == input.len());
            }
            check(name, &vec![0; input.len()], input.len(), false);
            let mut spare = input.clone();
            spare.push(0xff);
            check(name, &spare, input.len(), true);
        }
        for i in [0, 1] {
            let mut bad = pk.clone();
            bad[i] |= if i == 0 { 1 } else { 16 };
            check("soranet_kem::public_key", &bad, bad.len(), false);
            let mut embedded = sk.clone();
            let start = pk.len() - 32;
            let end = start + pk.len();
            embedded[start..end].copy_from_slice(&bad);
            embedded[end..end + 32].copy_from_slice(&hex([low_hash, high_hash][i]));
            check("soranet_kem::secret_key", &embedded, embedded.len(), false);
        }
        for i in [
            0,
            1,
            pk.len() - 32,
            sk.len() - 64,
            sk.len() - 33,
            sk.len() - 32,
        ] {
            let mut bad = sk.clone();
            if i == sk.len() - 32 {
                bad[i..].fill(0);
            } else {
                bad[i] ^= if i == 1 { 16 } else { 1 };
            }
            check("soranet_kem::secret_key", &bad, bad.len(), false);
        }
        for valid in [true, false] {
            let mut supplied = pk.clone();
            if !valid {
                *supplied.last_mut().unwrap() ^= 1;
            }
            self.call(
                "soranet_kem::key_pair",
                &[
                    byte(id),
                    bytes(&supplied),
                    size(pk.len()),
                    bytes(&sk),
                    size(sk.len()),
                ],
                Some(Value::Bool(valid)),
            );
        }
    }
}

fn vectors(vm: &Interpreter, peer: bool) {
    let mut p = Probe {
        vm,
        totals: Default::default(),
    };
    p.hex();
    p.ccm_lengths();
    let mut tree = p.call("iroha_merkle::empty", &[], None).0;
    let mut counts = [0; 4];
    let mut keccak_rounds = BTreeMap::new();
    for row in std::io::stdin().lines().map(Result::unwrap) {
        let fields: Vec<_> = row.split_whitespace().collect();
        let (&kind, args) = fields.split_first().unwrap();
        let index = match kind {
            "digest" => {
                p.digest(args);
                0
            }
            "keccak" => {
                p.keccak(args, &mut keccak_rounds);
                1
            }
            "leaf" => {
                tree = p.hashes(tree, args);
                2
            }
            "kem" if peer => {
                p.kem(args);
                3
            }
            _ => panic!("unexpected case {kind}"),
        };
        counts[index] += 1;
    }
    assert_eq!(counts, [56, 125, 68, if peer { 3 } else { 0 }]);
    assert_eq!(keccak_rounds.len(), 5);
    assert!(keccak_rounds.values().all(|&n| n == 25));
    for (name, (calls, checks)) in p.totals {
        println!("{name} matched {calls} calls ({checks} checks held)");
    }
}

fn main() {
    let (mut program, peer) = probe::load();
    let mut selected = vec![
        "sha3",
        "keccak",
        "hex",
        "iroha_hash",
        "iroha_merkle",
        "bls_pop",
        "sm4_block",
        "sm4_ccm",
        "sm4_gcm",
    ];
    if peer {
        selected.push("soranet_kem");
    }
    let vm = probe::run_examples(
        &mut program,
        &selected,
        if peer { (20, 70) } else { (19, 60) },
    );
    vectors(&vm, peer);
}
