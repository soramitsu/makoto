//! Shared checks for standalone host trial reference drivers.
use kamotsu::{commands::Ctx, Reporter};
use makoto_core::{FnId, IntTy, Program, TypeId};
use makoto_interp::{Interpreter, Limits, Outcome, Run, Value};
use std::path::PathBuf;

pub fn checked(run: &Run, name: &str) -> u64 {
    assert!(
        matches!(run.outcome, Outcome::Returned(_))
            && run.contracts_ok()
            && run.conformance.is_empty()
            && run.stats.unknown == 0
            && run.stats.unexplored_ghost_branches == 0
            && run.dropped_records == 0,
        "{name}: {:?}, {:?}, {:?}, {:?}",
        run.outcome,
        run.stats,
        run.violations.first(),
        run.unknown.first()
    );
    run.stats.held
}

pub fn size(n: usize) -> Value {
    Value::Int(n as i128, IntTy::Usize)
}
pub fn word(n: u64) -> Value {
    Value::Int(n.into(), IntTy::U64)
}
pub fn bytes(input: &[u8]) -> Value {
    Value::Array(
        input
            .iter()
            .map(|&b| Value::Int(b.into(), IntTy::U8))
            .collect(),
    )
}
pub fn ty(program: &Program, name: &str) -> TypeId {
    TypeId(
        program
            .types
            .iter()
            .position(|t| t.name().to_string() == name)
            .unwrap() as u32,
    )
}
pub fn hex(s: &str) -> Vec<u8> {
    if s == "-" {
        return vec![];
    }
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

pub fn byte(b: u8) -> Value {
    Value::Int(b.into(), IntTy::U8)
}

/// Each driver receives the package directory and digest of the entire linked export.
pub fn load() -> (Program, bool) {
    let mut args = std::env::args().skip(1);
    let root = PathBuf::from(args.next().unwrap());
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root.clone(), &reporter);
    let package = ctx.load().expect("load host trial");
    assert_eq!(package.inventory.tree.to_string(), args.next().unwrap());
    assert!(args.next().is_none());
    (package.program().clone(), root.ends_with("iroha_p2p"))
}

/// Run all original tests and examples in the selected modules, retaining the entire call graph.
pub fn run_examples<'p>(
    program: &'p mut Program,
    selected: &[&str],
    expected: (usize, usize),
) -> Interpreter<'p> {
    program
        .examples
        .retain(|ex| selected.contains(&ex.name.module.as_str()));
    let vm = Interpreter::new(program).unwrap().with_limits(Limits {
        max_steps: 300_000_000,
        ..Limits::default()
    });
    let mut held = 0;
    let mut tests = 0;
    for (i, f) in program.fns.iter().enumerate() {
        if f.test && selected.contains(&f.name.module.as_str()) {
            let run = vm
                .run_function(FnId(i as u32), &[], &[], &mut std::io::sink())
                .unwrap();
            held += checked(&run, &f.name.to_string());
            tests += 1;
        }
    }
    let examples = vm.run_examples(&mut std::io::sink()).unwrap();
    assert!(examples.constants.ok() && examples.constants.undecided.is_empty());
    for ex in &examples.examples {
        let name = ex.name.to_string();
        assert!(
            ex.passed() && ex.stated_outcome_matches != Some(false),
            "{name}: {:?}",
            ex.checks
        );
        held += checked(ex.run.as_ref().unwrap(), &name);
    }
    assert_eq!((tests, examples.examples.len()), expected);
    println!(
        "{tests} tests, {} examples and {held} checks held",
        examples.examples.len()
    );
    vm
}
