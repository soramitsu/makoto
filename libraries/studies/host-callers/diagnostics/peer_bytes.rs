//! Exercise linked peer byte operations without opening sockets.
pub mod probe;
use makoto_core::FnId;
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{bytes, checked, size};

fn option(v: Option<Value>) -> Value {
    Value::Option(v.map(Box::new))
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
                run.referents[args.len() - 1].as_ref(),
                Some(&bytes(data)),
                "{name} destination case {}",
                count.0
            );
        }
    }
    fn prefixes(&mut self) {
        for n in [
            0,
            1,
            227,
            228,
            229,
            304,
            65507,
            65508,
            65509,
            16777187,
            16777188,
            4294967267,
            4294967268,
            4294967295,
            usize::MAX,
        ] {
            let prefix = u32::try_from(n)
                .ok()
                .and_then(|sz| sz.checked_add(28))
                .map(|sz| bytes(&sz.to_be_bytes()));
            self.check(
                "credit_session::offer_prefix",
                &[size(n)],
                option(prefix),
                None,
            );
        }
    }
    fn shared(&mut self) {
        for bit in 0..=256 {
            let mut secret = [0u8; 32];
            if bit != 256 {
                secret[bit / 8] = 1 << (bit % 8);
            }
            self.check(
                "x25519_dalek::store_shared",
                &[bytes(&secret), bytes(&[0xff; 32])],
                Value::Bool(bit != 256),
                Some(&secret),
            );
        }
    }
    fn record(&mut self, fields: &[Vec<u8>]) {
        let [key, nonce, aad, plain, cipher] = fields else {
            panic!("malformed vector")
        };
        assert_eq!(key.len(), 32);
        assert_eq!(cipher.len(), plain.len() + 16);
        let prefix = match nonce.len() {
            12 => "",
            24 => "x",
            _ => panic!("invalid nonce"),
        };
        let mut compare = |op: &str, input: &[u8], capacity: usize, output: Option<&[u8]>| {
            let mut expected = vec![0xa5; capacity];
            let result = output.map(|data| {
                expected[..data.len()].copy_from_slice(data);
                size(data.len())
            });
            // Extra trailing bytes exercise prefix selection and preserved output tails.
            let args = [
                bytes(key),
                bytes(nonce),
                bytes(&[aad.as_slice(), &[0x81]].concat()),
                size(aad.len()),
                bytes(&[input, &[0xff]].concat()),
                size(input.len()),
                bytes(&vec![0xa5; capacity]),
            ];
            self.check(
                &format!("chacha20poly1305::{prefix}{op}"),
                &args,
                option(result),
                Some(&expected),
            );
        };
        compare("seal", plain, cipher.len() + 1, Some(cipher));
        compare("seal", plain, cipher.len() - 1, None);
        compare("open", cipher, plain.len() + 1, Some(plain));
        for i in [plain.len(), cipher.len() - 1] {
            let mut altered = cipher.clone();
            altered[i] ^= 0x80;
            compare("open", &altered, plain.len() + 1, None);
        }
    }
}
fn main() {
    let (mut program, peer) = probe::load();
    assert!(peer);
    let vm = probe::run_examples(
        &mut program,
        &[
            "credit_session",
            "soranet_session",
            "chacha20poly1305",
            "x25519_dalek",
        ],
        (6, 30),
    );
    let mut cases = Calls {
        vm: &vm,
        totals: Default::default(),
    };
    cases.prefixes();
    cases.shared();
    let lines = std::io::read_to_string(std::io::stdin()).unwrap();
    assert_eq!(lines.lines().count(), 24);
    for line in lines.lines() {
        cases.record(&line.split_whitespace().map(probe::hex).collect::<Vec<_>>());
    }
    for (name, (calls, checks)) in cases.totals {
        println!("{name} matched {calls} calls ({checks} checks held)");
    }
}
