//! Check bounded membership in the authenticated account prefix.
pub mod probe;
use makoto_core::FnId;
use makoto_interp::{Outcome, Value};
use probe::{bytes, checked, size};

fn main() {
    let (mut program, _) = probe::load();
    let name = "certified_outputs::selected";
    let id = FnId(
        program
            .fns
            .iter()
            .position(|f| f.name.to_string() == name)
            .unwrap() as u32,
    );
    let vm = probe::run_examples(&mut program, &["certified_outputs"], (5, 6));
    let (mut count, mut held) = (0, 0);
    let mut check = |keys: &[u8], accounts: usize, key: &[u8; 32]| {
        let args = [bytes(keys), size(accounts), bytes(key)];
        let expected = accounts <= 128
            && accounts <= keys.len() / 32
            && keys
                .chunks_exact(32)
                .take(accounts)
                .any(|candidate| candidate == key);
        let run = vm
            .run_function(id, &args, &[], &mut std::io::sink())
            .unwrap();
        held += checked(&run, name);
        assert_eq!(
            run.outcome,
            Outcome::Returned(Value::Bool(expected)),
            "case {count} with {accounts} accounts"
        );
        count += 1;
    };
    let key: [u8; 32] = std::array::from_fn(|i| (i * 7 + 11) as u8);
    check(&[], 0, &key);
    check(&[], usize::MAX, &key);
    check(&key, 1, &key);
    let repeated = key.repeat(129);
    check(&repeated, 128, &key);
    check(&repeated, 129, &key);
    check(&repeated[..128 * 32 - 1], 128, &key);
    // Require the full scan, then put the only matching key at the last slot.
    let mut other = key;
    other[31] ^= 1;
    let mut full = other.repeat(128);
    check(&full, 128, &key);
    full[127 * 32..].copy_from_slice(&key);
    check(&full, 127, &key);
    check(&full, 128, &key);
    for n in 0..32 {
        let mut changed = key;
        changed[n] ^= 1;
        check(&changed, 1, &key);
        let mut keys = changed.repeat(2);
        keys.extend_from_slice(&key);
        check(&keys, 2, &key);
        check(&keys, 3, &key);
        check(&keys[..keys.len() - 1], 3, &key);
        check(&keys[1..], 2, &key);
    }
    println!("{name} matched {count} calls ({held} checks held)");
}
