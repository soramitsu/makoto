//! Check all original genesis parser tests and specification examples in the linked package.
//! Exercise public JSON parsers against expected fields and the private extension parser
//! against exact offsets. Input is generated independently by genesis.py.
use kamotsu::{commands::Ctx, Reporter};
use makoto_core::{FnId, IntTy, TypeId};
use makoto_interp::{Interpreter, Limits, Outcome, Run, Value};
use std::{io::BufRead, path::PathBuf};

const MODULE: &str = "genesis_consensus";
fn bytes(data: &[u8]) -> Value {
    Value::Array(
        data.iter()
            .map(|&x| Value::Int(x.into(), IntTy::U8))
            .collect(),
    )
}
fn size(n: usize) -> Value {
    Value::Int(n as i128, IntTy::Usize)
}
fn integer(v: u64) -> Value {
    Value::Int(v.into(), IntTy::U64)
}
fn small(v: u32) -> Value {
    Value::Int(v.into(), IntTy::U32)
}
fn clean(name: &str, run: &Run) -> u64 {
    assert!(
        run.contracts_ok()
            && run.unknown.is_empty()
            && run.stats.unknown == 0
            && run.stats.unexplored_ghost_branches == 0
            && run.conformance.is_empty()
            && run.dropped_records == 0,
        "{name}: {:?}, {:?}, {:?}, {:?}",
        run.outcome,
        run.stats,
        run.violations.first(),
        run.unknown.first()
    );
    run.stats.held
}
fn main() {
    let mut args = std::env::args().skip(1);
    let root = PathBuf::from(args.next().unwrap());
    let reporter = Reporter::silent();
    let package = Ctx::new(root, &reporter).load().expect("invalid package");
    let tree = package.inventory.tree.to_string();
    println!("Source tree {tree}");
    assert_eq!(tree, args.next().expect("missing source tree"));
    assert!(args.next().is_none());

    // Select only this module’s examples. Keep every linked function and contract.
    let mut program = package.program().clone();
    program.examples.retain(|e| e.name.module == MODULE);
    // Checking two complete sumeragi_context values in the duplicate-key case
    // needs a UTF-8 predicate call per byte, beyond the default depth of 1,000.
    let interp = Interpreter::new(&program).unwrap().with_limits(Limits {
        max_spec_depth: 2_048,
        ..Limits::default()
    });
    let ty = |name: &str| {
        TypeId(
            program
                .types
                .iter()
                .position(|t| t.name().to_string() == name)
                .unwrap() as u32,
        )
    };
    let function = |name: &str| {
        FnId(
            program
                .fns
                .iter()
                .position(|f| f.name.module == MODULE && f.name.name == name)
                .unwrap() as u32,
        )
    };
    let mut tests = 0;
    let mut checks = 0;
    for f in program
        .fns
        .iter()
        .filter(|f| f.test && f.name.module == MODULE)
    {
        let run = interp
            .run_function(function(&f.name.name), &[], &[], &mut std::io::sink())
            .unwrap();
        checks += clean(&f.name.name, &run);
        assert_eq!(run.outcome, Outcome::Returned(Value::Unit));
        tests += 1;
    }
    let report = interp.run_examples(&mut std::io::sink()).unwrap();
    assert!(report.constants.ok() && report.constants.undecided.is_empty());
    for example in &report.examples {
        assert!(
            example.passed() && example.stated_outcome_matches != Some(false),
            "{:?}",
            example.name
        );
        checks += clean(&example.name.to_string(), example.run.as_ref().unwrap());
    }
    assert_eq!((tests, report.examples.len()), (5, 16));
    println!(
        "{tests} tests and {} examples, {checks} checks held",
        report.examples.len()
    );
    let cursor = |at: usize, end: usize| {
        Value::Struct(
            ty("genesis_consensus::Cursor"),
            vec![size(at), size(end), Value::Bool(true)],
        )
    };
    let span =
        |at: usize, end: usize| Value::Struct(ty("payload::Span"), vec![size(at), size(end)]);
    let metadata = |n: u64| {
        Value::Struct(
            ty("genesis_consensus::Metadata"),
            vec![
                Value::Bool(true),
                integer(n),
                small(1),
                bytes(&[0x42; 32]),
                Value::Struct(
                    ty("da_manifest::DaLayout"),
                    vec![size(16), size(2), size(2), size(64), size(8)],
                ),
                bytes(&[0x13; 32]),
                bytes(&[0xfd; 32]),
                integer(0),
                bytes(&[0; 32]),
            ],
        )
    };
    let amount = |m: u64, scale| {
        let mut b = [0; 64];
        b[..8].copy_from_slice(&m.to_le_bytes());
        Value::Struct(ty("quantity::Quantity"), vec![bytes(&b), small(scale)])
    };
    let election = |n| {
        Value::Struct(
            ty("genesis_consensus::Election"),
            vec![
                bytes(&[1; 32]),
                integer(n),
                bytes(&[
                    227, 93, 131, 158, 254, 164, 72, 157, 165, 95, 227, 119, 72, 164, 158, 14,
                ]),
                small(7),
                amount(12345, 2),
                amount(1, 9),
                integer(1),
                integer(2),
                integer(3),
                integer(4),
            ],
        )
    };
    let mut counts = [(0usize, 0usize); 3];
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split_whitespace().collect();
        let [label, kind, data, at, end, parameter, answer] = fields.as_slice() else {
            panic!("malformed case")
        };
        let buffer: Vec<_> = data
            .as_bytes()
            .chunks_exact(2)
            .map(|p| u8::from_str_radix(std::str::from_utf8(p).unwrap(), 16).unwrap())
            .collect();
        assert_eq!(buffer.len() * 2, data.len());
        let at = at.parse().unwrap();
        let end = end.parse().unwrap();
        let d = bytes(&buffer);
        let valid = *answer != "-";
        let number = || answer.parse().unwrap();
        let (index, args, out) = match *kind {
            "metadata" => (
                0,
                vec![d, span(at, end)],
                Value::Option(valid.then(|| Box::new(metadata(number())))),
            ),
            "election_parameters" => (
                1,
                vec![d, span(at, end)],
                Value::Option(valid.then(|| Box::new(election(number())))),
            ),
            "skip_value" => (
                2,
                vec![d, cursor(at, end), size(parameter.parse().unwrap())],
                Value::Bool(valid),
            ),
            _ => panic!("unknown case"),
        };
        let run = interp
            .run_function(function(kind), &args, &[], &mut std::io::sink())
            .unwrap();
        checks += clean(label, &run);
        assert_eq!(run.outcome, Outcome::Returned(out), "{label}");
        if index == 2 {
            // Even on a malformed extension the cursor must stay inside the original span.
            let Some(Value::Struct(_, fields)) = &run.referents[1] else {
                panic!("{label} missing cursor");
            };
            assert_eq!(fields[1], size(end), "{label}");
            let Value::Int(pos, IntTy::Usize) = fields[0] else {
                panic!("{label} invalid cursor")
            };
            assert!(at as i128 <= pos && pos <= end as i128, "{label}");
        }
        if index == 2 && valid {
            assert_eq!(
                run.referents[1],
                Some(cursor(number() as usize, end)),
                "{label}"
            );
        }
        counts[index].0 += 1;
        counts[index].1 += valid as usize;
    }
    assert_eq!(counts, [(41, 10), (57, 6), (145, 69)]);
    for (name, (total, accepted)) in ["metadata", "election_parameters", "skip_value"]
        .into_iter()
        .zip(counts)
    {
        println!("{name} passed {total} cases ({accepted} accepted)");
    }
    println!("{checks} checks held across all tests, examples and JSON cases");
}
