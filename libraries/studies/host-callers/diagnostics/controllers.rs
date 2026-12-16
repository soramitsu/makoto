//! Compare compact account controllers and big-endian block counters in a linked host trial.
pub mod probe;
use makoto_core::{FnId, IntTy};
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{bytes, checked, size};

fn option(v: Option<Value>) -> Value {
    Value::Option(v.map(Box::new))
}

// Compact single-account header, one minimal unsigned LEB128 field, then the
// fixed little-endian count of framed bytes including the algorithm octet.
fn wire(algorithm: u8, key: &[u8]) -> Vec<u8> {
    let mut out = vec![0; 4];
    let n = key.len() + 1;
    let mut len = 8 + 2 * n;
    while len >= 128 {
        out.push((len as u8) | 128);
        len >>= 7;
    }
    out.push(len as u8);
    out.extend((n as u64).to_le_bytes());
    for b in std::iter::once(algorithm).chain(key.iter().copied()) {
        out.extend([1, b]);
    }
    out
}

struct Calls<'a> {
    vm: &'a Interpreter<'a>,
    totals: std::collections::BTreeMap<String, (usize, u64)>,
}
impl Calls<'_> {
    fn check(&mut self, name: &str, args: &[Value], expected: Value, out: Option<&[u8]>) {
        let i = self
            .vm
            .program()
            .fns
            .iter()
            .position(|f| f.name.to_string() == name)
            .unwrap();
        let run = self
            .vm
            .run_function(FnId(i as u32), args, &[], &mut std::io::sink())
            .unwrap();
        let count = self.totals.entry(name.to_string()).or_default();
        count.0 += 1;
        count.1 += checked(&run, name);
        assert_eq!(
            run.outcome,
            Outcome::Returned(expected),
            "{name} case {}",
            count.0
        );
        if let Some(data) = out {
            assert_eq!(
                run.referents[2].as_ref(),
                Some(&bytes(data)),
                "{name} destination case {}",
                count.0
            );
        }
    }
    fn ed(&mut self) {
        let key = (0..32).map(|i| i * 7 + 3).collect::<Vec<u8>>();
        let authority = wire(0, &key);
        assert_eq!(authority.len(), 79);
        let mut data = authority.clone();
        data.push(0xa5);
        for used in (0..=82).chain([usize::MAX]) {
            self.check(
                "account_id::ed25519_key",
                &[bytes(&data), size(used)],
                option((used == 79).then(|| bytes(&key))),
                None,
            );
        }
        for at in [0, 1, 7, 127] {
            let mut input = vec![0x92; at];
            input.extend(&data);
            let end = at + 79;
            let name = "account_id::ed25519_key_at";
            for (pos, used) in [(at, end), (at, end - 1), (at, end + 1), (usize::MAX, end)] {
                self.check(
                    name,
                    &[bytes(&input), size(pos), size(used)],
                    option((pos == at && used == end).then(|| bytes(&key))),
                    None,
                );
            }
            for byte in 0..4 {
                input[at + byte] ^= 1;
                self.check(
                    name,
                    &[bytes(&input), size(at), size(end)],
                    option(None),
                    None,
                );
                input[at + byte] ^= 1;
            }
        }
    }
    fn secp(&mut self) {
        for prefix in [0, 1, 2, 3, 4, 255] {
            let mut key = [0x87; 33];
            key[0] = prefix;
            let data = wire(1, &key);
            for used in [80, 81, 82] {
                self.check(
                    "account_id::secp256k1_key",
                    &[bytes(&data), size(used)],
                    option((used == 81 && matches!(prefix, 2 | 3)).then(|| bytes(&key))),
                    None,
                );
            }
        }
    }
    fn sm2(&mut self) {
        // The framed body crosses 16,384 bytes at 8,187 key bytes.
        for n in [66, 67, 68, 8186, 8187, 8258, 8259] {
            let key = (0..n).map(|i| (13 * i + 7) as u8).collect::<Vec<_>>();
            let data = wire(10, &key);
            for (capacity, used) in [(n, n), (n + 2, n), (n - 1, n), (n + 2, n - 1)] {
                let ok = (67..=8258).contains(&n) && capacity >= n && used == n;
                let mut out = vec![0xa5; capacity];
                let args = [bytes(&data), size(data.len() - (n - used)), bytes(&out)];
                if ok {
                    out[..n].copy_from_slice(&key);
                }
                self.check(
                    "account_id::sm2_key",
                    &args,
                    option(ok.then(|| size(n))),
                    Some(&out),
                );
            }
        }
    }
    fn counters(&mut self) {
        let values = [
            0u32,
            1,
            2,
            255,
            256,
            65535,
            65536,
            0xff_ffff,
            0x100_0000,
            0x8000_0000,
            u32::MAX - 1,
            u32::MAX,
        ];
        for suffix in values {
            let mut block = std::array::from_fn::<u8, 16, _>(|i| (i * 29 + 7) as u8);
            block[12..].copy_from_slice(&suffix.to_be_bytes());
            for pos in values {
                let mut want = block;
                want[12..].copy_from_slice(&suffix.wrapping_add(pos).to_be_bytes());
                self.check(
                    "ctr32_be::block_at",
                    &[bytes(&block), Value::Int(pos.into(), IntTy::U32)],
                    bytes(&want),
                    None,
                );
            }
        }
    }
}
fn main() {
    let (mut program, _) = probe::load();
    let vm = probe::run_examples(&mut program, &["account_id", "ctr32_be"], (2, 10));
    let mut cases = Calls {
        vm: &vm,
        totals: Default::default(),
    };
    cases.ed();
    cases.secp();
    cases.sm2();
    cases.counters();
    for (name, (calls, checks)) in cases.totals {
        println!("{name} matched {calls} calls ({checks} checks held)");
    }
}
