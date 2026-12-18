//! Replay complete numeric frames with the interpreter's default limits.
pub mod probe;
use makoto_core::FnId;
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{bytes, checked, hex, size, ty};
use std::io::{self, BufRead};

fn main() {
    let (program, _) = probe::load();
    let vm = Interpreter::new(&program).unwrap();
    let name = "numeric_frame::valid";
    let kind = ty(&program, "numeric_frame::NumericKind");
    let index = program
        .fns
        .iter()
        .position(|f| f.name.to_string() == name)
        .unwrap();
    let mut held = 0;
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split_ascii_whitespace().collect();
        let [tag, start, end, data, expected] = fields.as_slice() else {
            panic!("bad numeric frame case")
        };
        let input = [
            Value::Enum(kind, tag.parse().unwrap()),
            bytes(&hex(data)),
            size(start.parse().unwrap()),
            size(end.parse().unwrap()),
        ];
        let run = vm
            .run_function(FnId(index as u32), &input, &[], &mut io::sink())
            .unwrap();
        held += checked(&run, name);
        let status = match *expected {
            "0" => false,
            "1" => true,
            _ => panic!("bad expected verdict"),
        };
        assert_eq!(
            run.outcome,
            Outcome::Returned(Value::Bool(status)),
            "{line}"
        );
        count += 1;
    }
    println!("{name} matched {count} calls ({held} checks held)");
}
