//! Execute the exact linked directory reader, including contracts and caller buffers.
use kamotsu::{commands::Ctx, Reporter};
use makoto_core::{FnId, IntTy};
use makoto_interp::{Interpreter, Limits, Outcome, Value};
use std::{fs, io::BufRead, path::PathBuf};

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

fn main() {
    let mut args = std::env::args().skip(1);
    let root = PathBuf::from(args.next().expect("missing package"));
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root, &reporter);
    let package = ctx.load().expect("load linked trial");
    assert_eq!(
        package.inventory.tree.to_string(),
        args.next().expect("missing source tree")
    );
    assert!(args.next().is_none());
    let program = package.program();
    let index = program
        .fns
        .iter()
        .position(|f| f.name.to_string() == "keyed_schema::reopen")
        .unwrap();
    // The largest retained table includes a 65,536-byte initial value.
    // Allow one CRC specification call per byte, plus the frame overhead.
    let interpreter = Interpreter::new(program).unwrap().with_limits(Limits {
        max_steps: 100_000_000,
        max_spec_depth: 70_000,
        max_spec_steps: 64_000_000,
        ..Limits::default()
    });
    let mut checks = 0;
    let mut total = 0;
    let mut accepted = 0;
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        let label = fields.next().unwrap();
        let data = fs::read(fields.next().unwrap()).unwrap();
        let used: usize = fields.next().unwrap().parse().unwrap();
        let pin = fs::read(fields.next().unwrap()).unwrap();
        let scratch: usize = fields.next().unwrap().parse().unwrap();
        let capacity: usize = fields.next().unwrap().parse().unwrap();
        let expected = fields.next().unwrap();
        assert!(fields.next().is_none() && pin.len() == 32);
        let mut out = vec![0x5a; capacity];
        let args = [
            bytes(&data),
            size(used),
            bytes(&pin),
            bytes(&vec![0xa5; scratch]),
            bytes(&out),
        ];
        let run = interpreter
            .run_function(FnId(index as u32), &args, &[], &mut std::io::sink())
            .unwrap();
        let result = if expected == "-" {
            None
        } else {
            let directory = fs::read(expected).unwrap();
            out[..directory.len()].copy_from_slice(&directory);
            accepted += 1;
            Some(Box::new(size(directory.len())))
        };
        assert_eq!(
            run.outcome,
            Outcome::Returned(Value::Option(result)),
            "{label}: {:?}, {:?}",
            run.violations.first(),
            run.unknown.first()
        );
        assert!(
            run.contracts_ok()
                && run.unknown.is_empty()
                && run.stats.unknown == 0
                && run.stats.unexplored_ghost_branches == 0
                && run.conformance.is_empty()
                && run.dropped_records == 0,
            "{label}: {:?}, {:?}, {:?}",
            run.stats,
            run.violations.first(),
            run.unknown.first()
        );
        assert!(
            run.referents[4].as_ref() == Some(&bytes(&out)),
            "{label}: output buffer mismatch"
        );
        if used > data.len() || used > 16_777_216 {
            assert!(
                run.referents[3].as_ref() == Some(&args[3]),
                "{label}: changed scratch on invalid extent"
            );
        }
        total += 1;
        checks += run.stats.held;
        println!("{label} passed ({} steps)", run.steps);
    }
    assert_eq!((total, accepted), (97, 15));
    let checked = total;
    println!("{total} directory cases passed ({accepted} accepted, {checked} with contracts, {checks} checks held)");
}
