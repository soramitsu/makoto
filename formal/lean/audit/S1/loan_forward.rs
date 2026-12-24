//! Run every borrower in the exact Core file with 256 distinct input devices.
use makoto_core::{FnId, IntTy, Program, TypeId};
use makoto_interp::{Interpreter, Outcome, Value};
use std::{env, fs};

fn device(bytes: &[u8; 22]) -> Value {
    let strip = |data: &[u8]| {
        let cells = data
            .iter()
            .map(|x| Value::Int(i128::from(*x), IntTy::U8))
            .collect();
        Value::Struct(TypeId(0), vec![Value::Array(cells)])
    };
    Value::Struct(TypeId(1), vec![strip(&bytes[..11]), strip(&bytes[11..])])
}

fn extract(value: &Value) -> [u8; 22] {
    let mut posted = [0; 22];
    let Value::Struct(TypeId(1), fields) = value else {
        panic!("not a Device");
    };
    for (i, strip) in fields.iter().enumerate() {
        let Value::Struct(TypeId(0), data) = strip else {
            panic!("not a Strip");
        };
        let [Value::Array(row)] = data.as_slice() else {
            panic!("missing array");
        };
        for (j, cell) in row.iter().enumerate() {
            let Value::Int(n, IntTy::U8) = cell else {
                panic!("non-byte element");
            };
            posted[11 * i + j] = u8::try_from(*n).unwrap();
        }
    }
    assert_eq!(*value, device(&posted));
    posted
}

fn main() {
    let core = fs::read(env::args_os().nth(1).unwrap()).unwrap();
    let program: Program = serde_json::from_slice(&core).unwrap();
    assert_eq!(program.to_canonical_json().unwrap().as_bytes(), core);
    makoto_validate::validate(&program).unwrap();
    let vm = Interpreter::new(&program).unwrap();
    let mut report = Vec::new();
    for id in 5..=9 {
        let data: Vec<[u8; 22]> = (0..=255u8)
            .map(|x| std::array::from_fn(|j| x.wrapping_add((j * 89) as u8)))
            .collect();
        let args: Vec<_> = data.iter().map(|d| (vec![device(d)], vec![])).collect();
        let runs = vm.run_function_batch(FnId(id), &args).unwrap();
        assert_eq!(runs.len(), data.len());
        for (row, run) in data.into_iter().zip(runs) {
            assert_eq!(run.outcome, Outcome::Returned(Value::Unit));
            assert!(run.contracts_ok() && run.unknown.is_empty() && run.conformance.is_empty());
            assert!(run.output.is_empty() && run.stderr.is_empty() && run.dropped_records == 0);
            let stats = run.stats;
            assert_eq!(
                stats.failed + stats.unknown + stats.ill_defined + stats.unexplored_ghost_branches,
                0
            );
            assert_eq!((run.allocations, run.tasks_spawned), (0, 0));
            let [Some(value)] = run.referents.as_slice() else {
                panic!("expected one returned Device");
            };
            report.push((id, run.steps, stats.held, row, extract(value)));
        }
    }
    println!("{}", serde_json::to_string(&report).unwrap());
}
