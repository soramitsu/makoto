//! RFC 8032 section 7.1, TEST 1 and TEST 2, from the pinned conformance suite.
pub mod probe;
use makoto_core::FnId;
use makoto_interp::{Interpreter, Limits, Outcome, Value};
use probe::{bytes, checked, hex, size};
fn main() {
    let (program, _) = probe::load();
    let vm = Interpreter::new(&program).unwrap().with_limits(Limits {
        max_steps: 300_000_000,
        ..Limits::default()
    });
    let invoke = |name: &str, args: &[Value], expected: Value, output: Option<Value>| {
        let index = program
            .fns
            .iter()
            .position(|f| f.name.to_string() == name)
            .unwrap();
        let run = vm
            .run_function(FnId(index as u32), args, &[], &mut std::io::sink())
            .unwrap();
        let held = checked(&run, name);
        assert_eq!(run.outcome, Outcome::Returned(expected), "{name}");
        if let Some(want) = output {
            assert_eq!(run.referents[3].as_ref(), Some(&want), "{name}");
        }
        println!(
            "{name} matched, {} steps, {held} held, 0 unknown",
            run.steps
        );
    };

    // TEST 1 signs the empty prefix of a nonempty backing slice. Check
    // every written byte, including those initially set to a sentinel.
    let seed = bytes(&hex(
        "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
    ));
    let public = bytes(&hex(
        "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
    ));
    let expected = bytes(&hex(concat!(
        "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155",
        "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
    )));
    invoke(
        "ed25519_dalek::public_key",
        std::slice::from_ref(&seed),
        public,
        None,
    );
    invoke(
        "ed25519_dalek::sign",
        &[seed, bytes(b"ignored tail"), size(0), bytes(&[0xa5; 64])],
        Value::Bool(true),
        Some(expected),
    );

    // TEST 2 occurs both alone and at an offset in a larger buffer.
    let key = bytes(&hex(
        "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
    ));
    let signature = bytes(&hex(concat!(
        "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da",
        "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
    )));
    for (name, args) in [
        (
            "ed25519_dalek::verify_strict",
            vec![key.clone(), signature.clone(), bytes(b"r")],
        ),
        (
            "ed25519_dalek::verify_prime_order_range",
            vec![key, signature, bytes(b"*r*"), size(1), size(2)],
        ),
    ] {
        invoke(name, &args, Value::Bool(true), None);
    }
}
