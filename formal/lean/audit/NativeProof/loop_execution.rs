// Observe actual contract checks on the projected loop and its modified Core.
use makoto_core::{FnId, IntTy, Program};
use makoto_interp::{Interpreter, Outcome, Value};
use std::io;

fn main() {
    let program: Program = serde_json::from_reader(io::stdin()).unwrap();
    let index = program
        .fns
        .iter()
        .position(|f| f.name.module == "main" && f.name.name == "countdown")
        .unwrap();
    let interpreter = Interpreter::new(&program)
        .unwrap()
        .with_contract_checking(true);
    for n in [0, 1, 2, 17, 128] {
        let run = interpreter
            .run_function(
                FnId(index as u32),
                &[Value::Int(n, IntTy::U32)],
                &[],
                &mut io::sink(),
            )
            .unwrap();
        assert_eq!(run.outcome, Outcome::Returned(Value::Unit));
        assert_eq!(
            run.stats.unknown + run.stats.ill_defined + run.dropped_records,
            0
        );
        assert!(run.domain_violations.is_empty());
        let failures: Vec<_> = run.violations.iter().map(|v| v.id.to_string()).collect();
        println!(
            "{}",
            serde_json::json!([n, run.stats.held, run.stats.failed, failures])
        );
    }
}
