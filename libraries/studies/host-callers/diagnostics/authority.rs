//! Run the ordered peer tuple comparison on the linked credit implementation.
pub mod probe;
use makoto_core::FnId;
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{bytes, checked, hex, size};
use std::io::{self, BufRead};

fn main() {
    let (program, peer) = probe::load();
    assert!(peer);
    let vm = Interpreter::new(&program).unwrap();
    let name = "credit_record::authority";
    let index = program
        .fns
        .iter()
        .position(|f| f.name.to_string() == name)
        .unwrap();
    let mut inputs = Vec::new();
    let mut answers = Vec::new();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split_ascii_whitespace().collect();
        let [out, network, a, b, session, transport, geometry, bind, len, after] =
            fields.as_slice()
        else {
            panic!("authority case")
        };
        let mut args: Vec<_> = [out, network, a, b, session, transport, geometry]
            .into_iter()
            .map(|s| bytes(&hex(s)))
            .collect();
        args.push(Value::Bool(match *bind {
            "0" => false,
            "1" => true,
            _ => panic!("bind"),
        }));
        let result = match *len {
            "-" => None,
            "465" => Some(Box::new(size(465))),
            "531" => Some(Box::new(size(531))),
            _ => panic!("size"),
        };
        inputs.push((args, vec![]));
        answers.push((Value::Option(result), bytes(&hex(after))));
    }

    let mut held = 0;
    for (batch, expected) in inputs.chunks(12).zip(answers.chunks(12)) {
        let runs = vm.run_function_batch(FnId(index as u32), batch).unwrap();
        assert_eq!(runs.len(), batch.len());
        for (run, (result, out)) in runs.iter().zip(expected) {
            held += checked(run, name);
            assert_eq!(run.outcome, Outcome::Returned(result.clone()));
            assert_eq!(run.referents[0].as_ref(), Some(out));
        }
    }
    println!(
        "{name} matched {} calls ({held} checks held)",
        answers.len()
    );
}
