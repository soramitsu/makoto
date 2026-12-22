//! Differential run of the private procedures in the released Core program.
use makoto_core::{FnId, IntTy, Program, TypeId};
use makoto_interp::{Interpreter, Outcome, Value};
use std::{env, fs};

fn byte(x: u8) -> Value {
    Value::Int(i128::from(x), IntTy::U8)
}

fn pairs(bytes: &[u8; 28]) -> Value {
    let row = |xs: &[u8]| {
        Value::Struct(
            TypeId(0),
            vec![
                Value::Array(xs[..6].iter().copied().map(byte).collect()),
                byte(xs[6]),
            ],
        )
    };
    let pair = |xs: &[u8]| Value::Struct(TypeId(1), vec![row(xs), row(&xs[7..])]);
    Value::Array(vec![pair(bytes), pair(&bytes[14..])])
}

// The two calls to fan sandwich the copy of the other pair's right flag.
// The final operation copies left.bytes[2] to right.bytes[1]. The complete
// update is idempotent, so count's final dispatch suffices even at n = 0.
fn expected(mut data: [u8; 28]) -> Value {
    data[14] = data[13];
    data[16] = 8;
    data[20] = 9;
    data[21] = data[13];
    data[22] = 8;
    data[27] = 9;
    pairs(&data)
}

fn flatten(value: &Value, bytes: &mut Vec<u8>) {
    match value {
        Value::Int(v, IntTy::U8) => bytes.push(u8::try_from(*v).unwrap()),
        Value::Array(xs) | Value::Struct(_, xs) => {
            for item in xs {
                flatten(item, bytes);
            }
        }
        _ => panic!("unexpected field type"),
    }
}

fn main() {
    let core = fs::read(env::args_os().nth(1).unwrap()).unwrap();
    let program: Program = serde_json::from_slice(&core).unwrap();
    assert_eq!(program.to_canonical_json().unwrap().as_bytes(), core);
    makoto_validate::validate(&program).unwrap();
    let vm = Interpreter::new(&program).unwrap();
    let mut report = Vec::new();
    for (id, first) in [(9, 0u8), (10, 1u8)] {
        let inputs: Vec<_> = (first..=255)
            .map(|x| {
                let data = std::array::from_fn(|i| x.wrapping_add((i * 89) as u8));
                (data, (vec![byte(x), pairs(&data)], vec![]))
            })
            .collect();
        let args: Vec<_> = inputs.iter().map(|(_, arg)| arg.clone()).collect();
        let runs = vm.run_function_batch(FnId(id), &args).unwrap();
        assert_eq!(runs.len(), inputs.len());
        for ((x, (data, _)), run) in (first..=255).zip(inputs).zip(runs) {
            let result = if id == 9 {
                Value::Int(i128::from(x), IntTy::U16)
            } else {
                byte(x - 1)
            };
            assert!(
                matches!(&run.outcome, Outcome::Returned(v) if *v == result),
                "function {id}, input {x}: {:?}",
                run.outcome
            );
            assert_eq!(
                run.referents,
                [None, Some(expected(data))],
                "function {id}, input {x}"
            );
            assert!(run.contracts_ok() && run.unknown.is_empty() && run.conformance.is_empty());
            assert!(run.output.is_empty() && run.stderr.is_empty() && run.dropped_records == 0);
            let stats = run.stats;
            assert_eq!(
                stats.failed + stats.unknown + stats.ill_defined + stats.unexplored_ghost_branches,
                0
            );
            assert_eq!((run.allocations, run.tasks_spawned), (0, 0));
            let Outcome::Returned(Value::Int(answer, _)) = run.outcome else {
                panic!("missing scalar return");
            };
            let mut written = Vec::new();
            flatten(run.referents[1].as_ref().unwrap(), &mut written);
            assert_eq!(written.len(), 28);
            report.push((id, x, run.steps, stats.held, data, answer, written));
        }
    }
    println!("{}", serde_json::to_string(&report).unwrap());
}
