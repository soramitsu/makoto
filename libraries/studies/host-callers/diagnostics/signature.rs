//! Check the compact signature decoder in the complete linked program.
pub mod probe;
use makoto_core::FnId;
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{bytes, checked, hex};
use std::io::{self, BufRead};

fn main() {
    let (program, _) = probe::load();
    let vm = Interpreter::new(&program).unwrap();
    let name = "signed_payload::decode_signature";
    let index = program
        .fns
        .iter()
        .position(|f| f.name.to_string() == name)
        .unwrap();
    let mut held = 0;
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (wire, result) = line.split_once(' ').expect("signature and expected result");
        let expected = match result {
            "-" => Value::Option(None),
            _ => {
                let raw = hex(result);
                assert_eq!(raw.len(), 64);
                Value::Option(Some(Box::new(bytes(&raw))))
            }
        };
        let run = vm
            .run_function(
                FnId(index as u32),
                &[bytes(&hex(wire))],
                &[],
                &mut io::sink(),
            )
            .unwrap();
        held += checked(&run, name);
        assert_eq!(
            run.outcome,
            Outcome::Returned(expected),
            "{name} case {count}"
        );
        count += 1;
    }
    println!("{name} matched {count} calls ({held} checks held)");
}
