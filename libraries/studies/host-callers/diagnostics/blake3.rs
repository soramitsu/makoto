//! Checked execution of the original BLAKE3 module against Rust XOF vectors.
use kamotsu::{commands::Ctx, Reporter};
use makoto_core::{FnId, IntTy};
use makoto_interp::{Interpreter, Limits, Outcome, Run, Value};
use std::{io::BufRead, path::PathBuf};

fn bytes(data: &[u8]) -> Value {
    Value::Array(
        data.iter()
            .map(|&b| Value::Int(b.into(), IntTy::U8))
            .collect(),
    )
}
fn size(n: usize) -> Value {
    Value::Int(n as i128, IntTy::Usize)
}
fn chunk(n: u64) -> Value {
    Value::Int(n.into(), IntTy::U64)
}
fn fields(state: &Value) -> &[Value] {
    let Value::Struct(_, fields) = state else {
        panic!("Expected a Stream")
    };
    assert_eq!(fields.len(), 9);
    fields
}
fn count(name: impl std::fmt::Display, passed: bool, run: &Run) -> (u64, u64) {
    assert!(
        passed
            && run.contracts_ok()
            && run.unknown.is_empty()
            && run.conformance.is_empty()
            && run.stats.failed == 0
            && run.stats.unknown == 0
            && run.stats.ill_defined == 0
            && run.stats.unexplored_ghost_branches == 0
            && run.dropped_records == 0,
        "{name}: {:?}, first failure {:?}, first unknown {:?}",
        run.stats,
        run.violations.first(),
        run.unknown.first()
    );
    (run.steps, run.stats.held)
}

fn main() {
    let mut args = std::env::args().skip(1);
    let root = PathBuf::from(args.next().expect("missing package"));
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root, &reporter);
    let package = ctx.load().expect("load linked trial");
    assert_eq!(package.inventory.tree.to_string(), args.next().unwrap());
    assert!(args.next().is_none());
    let program = package.program();
    let interpreter = Interpreter::new(program).unwrap().with_limits(Limits {
        max_steps: 200_000_000,
        ..Limits::default()
    });
    let constants = interpreter.check_constants().unwrap();
    assert!(
        constants.ok() && constants.undecided.is_empty(),
        "{constants:?}"
    );
    let mut steps = 0;
    let mut checks = 0;
    let examples = interpreter.run_examples(&mut std::io::sink()).unwrap();
    for ex in &examples.examples {
        let (n, held) = count(
            &ex.name,
            ex.passed(),
            ex.run.as_ref().expect("example did not run"),
        );
        steps += n;
        checks += held;
    }
    let tests = interpreter.run_tests(&mut std::io::sink()).unwrap();
    for test in &tests.tests {
        let name = test.name.to_string();
        let (n, held) = count(&name, test.passed(), &test.run);
        println!("{name} passed {n} steps, {held} held checks.");
        steps += n;
        checks += held;
    }
    assert_eq!((tests.tests.len(), examples.examples.len()), (2, 8));
    println!(
        "{} tests and {} examples passed in {steps} steps with {checks} checks",
        tests.tests.len(),
        examples.examples.len()
    );

    let mut invoke = |name: &str, input: &[Value]| {
        let key = format!("blake3::{name}");
        let index = program
            .fns
            .iter()
            .position(|f| f.name.to_string() == key)
            .unwrap();
        let run = interpreter
            .run_function(FnId(index as u32), input, &[], &mut std::io::sink())
            .unwrap();
        let Outcome::Returned(v) = &run.outcome else {
            panic!("Function {name} failed: {:?}", run.outcome)
        };
        let (n, held) = count(name, true, &run);
        steps += n;
        checks += held;
        (v.clone(), run.referents)
    };
    let data: Vec<_> = (0usize..=4096).map(|i| (i * 157 + i / 13) as u8).collect();
    let mut lines = std::io::stdin().lock().lines();
    let mut prefixes = 0;
    let mut outputs = 0;
    for mode in 0..3 {
        let mut stream = match mode {
            0 => invoke("start", &[]).0,
            1 => invoke("start_derive", &[bytes(b"")]).0,
            _ => invoke("start_derive", &[bytes("時系列/例2026".as_bytes())]).0,
        };
        let mut at = 0;
        for n in [
            0, 1, 31, 63, 64, 65, 256, 1023, 1024, 1025, 2048, 2049, 3072, 3073, 4096, 4097,
        ] {
            let line = lines.next().unwrap().unwrap();
            let hex = line.strip_prefix(&format!("{mode} {n} ")).unwrap();
            assert_eq!(hex.len(), 386);
            let expected: Vec<_> = (0..hex.len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
                .collect();
            while at < n {
                let (ok, mut refs) =
                    invoke("push", &[stream, Value::Int(data[at].into(), IntTy::U8)]);
                assert_eq!(ok, Value::Bool(true));
                stream = refs[0].take().unwrap();
                let s = fields(&stream);
                let count = (at / 1024) as u64;
                assert_eq!(s[4], size(at % 64 + 1));
                assert_eq!(s[5], size((at / 64) % 16));
                assert_eq!(s[6], chunk(count));
                assert_eq!(s[8], size(count.count_ones() as usize));
                at += 1;
            }
            assert_eq!(
                invoke("finish", std::slice::from_ref(&stream)).0,
                bytes(&expected[..32])
            );
            prefixes += 1;
            for len in [0, 1, 31, 32, 63, 64, 65, 128, 129, 193] {
                // An untouched byte must always disagree with the reference.
                let initial: Vec<u8> = expected[..len].iter().map(|b| !*b).collect();
                let (ret, refs) = invoke("finish_xof", &[stream.clone(), bytes(&initial)]);
                assert_eq!(ret, Value::Unit);
                assert_eq!(refs[1], Some(bytes(&expected[..len])));
                outputs += 1;
            }
        }
    }
    assert!(lines.next().is_none());
    println!("Matched {prefixes} Rust digest prefixes and {outputs} XOF outputs");
    // Exercise carry lengths too large for actual input. Only byte counters and
    // stack access are checked for these manufactured chaining values.
    let empty = invoke("start", &[]).0;
    let synthetic = |n: u64, depth: usize, blocks: usize, used: usize| {
        let mut state = empty.clone();
        let Value::Struct(_, s) = &mut state else {
            unreachable!()
        };
        s[4] = size(used);
        s[5] = size(blocks);
        s[6] = chunk(n);
        s[8] = size(depth);
        state
    };
    let byte = Value::Int(42, IntTy::U8);
    for level in 0..54 {
        let next = 1u64 << level;
        let state = synthetic(next - 1, level, 15, 64);
        let (ok, refs) = invoke("push", &[state, byte.clone()]);
        assert_eq!(ok, Value::Bool(true));
        let s = fields(refs[0].as_ref().unwrap());
        assert_eq!(s[4], size(1));
        assert_eq!(s[5], size(0));
        assert_eq!(s[6], chunk(next));
        assert_eq!(s[8], size(1));
    }
    let limit = (1u64 << 54) - 1;
    let (ok, refs) = invoke("push", &[synthetic(limit, 54, 15, 63), byte.clone()]);
    assert_eq!(ok, Value::Bool(true));
    let full = refs[0].as_ref().unwrap();
    assert_eq!(fields(full)[4], size(64));
    for state in [
        full.clone(),
        synthetic(1, 0, 15, 64),
        synthetic(0, 54, 15, 64),
        synthetic(0, 55, 0, 0),
        synthetic(limit + 1, 0, 0, 0),
        synthetic(0, 0, 16, 0),
        synthetic(0, 0, 0, 65),
    ] {
        let (ok, refs) = invoke("push", &[state.clone(), byte.clone()]);
        assert_eq!(ok, Value::Bool(false));
        assert_eq!(refs[0], Some(state));
    }
    println!("Matched 54 carry lengths, the final permitted byte and 7 atomic rejections");
    println!("Total {steps} steps with {checks} checks held");
}
