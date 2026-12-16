//! RFC 8032 section 7.1, TEST 2, from the pinned conformance suite.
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
        let index = program
            .fns
            .iter()
            .position(|f| f.name.to_string() == name)
            .unwrap();
        let run = vm
            .run_function(FnId(index as u32), &args, &[], &mut std::io::sink())
            .unwrap();
        println!(
            "{name} {:?}, {} steps, {} held, {} unknown",
            run.outcome, run.steps, run.stats.held, run.stats.unknown
        );
        assert_eq!(run.outcome, Outcome::Returned(Value::Bool(true)));
        checked(&run, name);
    }
}
