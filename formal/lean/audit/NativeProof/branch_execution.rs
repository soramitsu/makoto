// Run the real contract-enabled interpreter on Core supplied by the audit.
use makoto_core::{FnId, IntTy, Program};
use makoto_interp::{Interpreter, Outcome, Value};
use std::io;

fn main() {
    let program: Program = serde_json::from_reader(io::stdin()).unwrap();
    let index = program
        .fns
        .iter()
        .position(|f| f.name.module == "main" && f.name.name == "compare")
        .unwrap();
    let interp = Interpreter::new(&program)
        .unwrap()
        .with_contract_checking(true);
    let min = i32::MIN;
    let max = i32::MAX;
    for (x, y) in [
        (-1, 7),
        (7, 7),
        (9, 2),
        (min, max),
        (max, min),
        (min, min),
        (max, max),
    ] {
        let args = [x, y].map(|n| Value::Int(i128::from(n), IntTy::I32));
        let run = interp
            .run_function(FnId(index as u32), &args, &[], &mut io::sink())
            .unwrap();
        assert_eq!(run.outcome, Outcome::Returned(Value::Unit));
        assert_eq!(
            run.stats.unknown + run.stats.ill_defined + run.dropped_records,
            0
        );
        let failures: Vec<_> = run
            .violations
            .iter()
            .map(|record| record.id.to_string())
            .collect();
        println!(
            "{}",
            serde_json::json!([x, y, run.stats.held, run.stats.failed, failures])
        );
    }
}
