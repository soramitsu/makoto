//! Exercise the linked GHASH and POLYVAL implementations against RustCrypto field vectors.
pub mod probe;
use makoto_core::FnId;
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{bytes, checked, hex, size};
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

    fn vector(&mut self, case: usize, module: &str, expected: &[u8]) {
        let mut key: [u8; 16] = std::array::from_fn(|j| (j * 19 + case + 149) as u8);
        let mut block: [u8; 16] = std::array::from_fn(|j| (j * 59 + case + 73) as u8);
        if case < 128 {
            key.fill(0);
            key[case / 8] = 1 << (case % 8);
        }
        if (128..256).contains(&case) {
            block.fill(0);
            block[(case - 128) / 8] = 1 << (case % 8);
        }
        if module == "polyval" {
            assert_eq!(expected.len(), 32);
            self.call(
                "polyval::mul_x",
                &[bytes(&key)],
                Some(bytes(&expected[16..])),
            );
        } else {
            assert_eq!(expected.len(), 16);
        }
        let (mut state, _) = self.call(&format!("{module}::new"), &[bytes(&key)], None);
        state = self.mutate(
            &format!("{module}::update"),
            &[state, bytes(&block)],
            Value::Unit,
            0,
        );
        if case >= 256 {
            let data: [u8; 81] = std::array::from_fn(|j| (j * 37 + case * 71 + 109) as u8);
            let split = case - 256;
            for (start, end) in [(3, 3 + split % 66), (7, 7 + (split * 7) % 66)] {
                state = self.mutate(
                    &format!("{module}::update_padded_range"),
                    &[state, bytes(&data), size(start), size(end)],
                    Value::Bool(true),
                    0,
                );
            }
            state = self.mutate(
                &format!("{module}::update_padded"),
                &[state, bytes(&block)],
                Value::Unit,
                0,
            );
        }
        if case < 4 {
            for (a, b, valid) in [
                (16, 16, true),
                (4, 3, false),
                (0, 17, false),
                (usize::MAX, usize::MAX, false),
            ] {
                let next = self.mutate(
                    &format!("{module}::update_padded_range"),
                    &[state.clone(), bytes(&block), size(a), size(b)],
                    Value::Bool(valid),
                    0,
                );
                assert_eq!(next, state);
            }
        }
        self.call(
            &format!("{module}::finalize"),
            &[state],
            Some(bytes(&expected[..16])),
        );
    }
}
fn main() {
    let (mut program, peer) = probe::load();
    assert!(peer);
    let vm = probe::run_examples(&mut program, &["ghash", "polyval"], (0, 22));
    let mut p = Probe {
        vm: &vm,
        totals: Default::default(),
    };
    let mut count = 0;
    for (idx, row) in std::io::stdin().lines().map(Result::unwrap).enumerate() {
        let (g, v) = row.split_once(' ').unwrap();
        p.vector(idx, "ghash", &hex(g));
        p.vector(idx, "polyval", &hex(v));
        count += 1;
    }
    assert_eq!(count, 384);
    for (name, (calls, checks)) in p.totals {
        println!("{name} matched {calls} calls ({checks} checks held)");
    }
}
