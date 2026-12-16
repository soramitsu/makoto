//! Inspect a real host trial without producing evidence or changing its policy.
use kamotsu::{certify, commands::Ctx, prove, Reporter};
use makoto_core::{FnId, IntTy, Program};
use makoto_interp::{Interpreter, Limits, Outcome, ResourceLimit, Run, Value};
use std::{collections::BTreeSet, io::BufRead, path::PathBuf};
use ukehi::ItemKind;

fn count(name: impl std::fmt::Display, passed: bool, run: &Run) -> (u64, u64) {
    assert!(
        passed
            && run.stats.failed == 0
            && run.stats.unknown == 0
            && run.stats.ill_defined == 0
            && run.stats.unexplored_ghost_branches == 0
            && run.dropped_records == 0,
        "{name}: {:?}, outcome {:?}, first failure {:?}, first unknown {:?}",
        run.stats,
        run.outcome,
        run.violations.first(),
        run.unknown.first()
    );
    (run.steps, run.stats.held)
}

// Make the first scratch request observable without reading any host file.
// A valid prefix should reach the allocation even if the backing slice is larger.
fn check_paths(program: &Program) {
    let interpreter = Interpreter::new(program).unwrap().with_limits(Limits {
        max_workspace_bytes: 0,
        ..Limits::default()
    });
    for name in ["operator_profile::read", "operator_profile::read_policy"] {
        let id = program
            .fns
            .iter()
            .position(|f| f.name.to_string() == name)
            .unwrap();
        let mut refused = 0;
        let mut reached = 0;
        for size in [0, 1, 2, 4094, 4095, 4096, 4097] {
            for length in [0, 1, 2, 4094, 4095, 4096, 4097, u64::MAX] {
                let args = [
                    Value::Array(vec![Value::Int(97, IntTy::U8); size]),
                    Value::Int(length.into(), IntTy::Usize),
                    Value::Array(vec![Value::Int(1, IntTy::U8); 48]),
                ];
                let run = interpreter
                    .run_function(FnId(id as u32), &args, &[], &mut std::io::sink())
                    .unwrap();
                let expected = if (1..=4095).contains(&length) && length <= size as u64 {
                    reached += 1;
                    Outcome::ResourceLimit(ResourceLimit::Workspace(0))
                } else {
                    refused += 1;
                    Outcome::Returned(Value::Option(None))
                };
                count(
                    format!("{name} size={size} length={length} expected {expected:?}"),
                    run.outcome == expected,
                    &run,
                );
            }
        }
        println!("{name} rejected {refused} malformed lengths without scratch, {reached} reached allocation");
    }
}

fn main() {
    let mut args = std::env::args_os().skip(1);
    let root = PathBuf::from(args.next().expect("expected trial package"));
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root, &reporter);
    let package = ctx.load().expect("cannot load trial package");
    let mode = args.next();
    assert!(args.next().is_none());
    if mode.as_deref() == Some(std::ffi::OsStr::new("--check-paths")) {
        assert_eq!(package.name(), "iroha_config");
        return check_paths(package.program());
    }
    if let Some(flag) = &mode {
        assert_eq!(flag, "--open-goals");
    }
    let generated = prove::generate_goals(&package).expect("cannot regenerate obligations");
    let records = certify::examples(&package, &generated);
    let mut lines = std::io::stdin().lock().lines().map(Result::unwrap);
    assert_eq!(lines.next().unwrap(), package.inventory.tree.to_string());
    let mut ids = BTreeSet::new();
    let mut replayed = BTreeSet::new();
    let mut pending = BTreeSet::new();
    assert_eq!(
        generated.obligations.list.len(),
        generated.bundle.goal_names.len()
    );
    for (o, goal) in generated
        .obligations
        .list
        .iter()
        .zip(&generated.bundle.goal_names)
    {
        let line = lines.next().expect("short coverage inventory");
        let (fields, status) = line.rsplit_once('\t').unwrap();
        assert_eq!(
            fields,
            format!("{}\t{}\t{}", o.id, o.class.as_str(), goal.digest)
        );
        assert!(ids.insert(o.id.as_str()));
        match status {
            "proved" => {
                replayed.insert(o.id.as_str());
            }
            "open" => {
                pending.insert(o.item.as_str());
            }
            _ => panic!("unexpected status {status}"),
        }
    }
    assert!(lines.next().is_none(), "extra coverage records");

    // Measure the package specification rules twice. Crediting every goal
    // in the second pass isolates missing examples from unproved ones.
    let facts = certify::facts(&package, ofuda::Rebuild::NotPerformed);
    let reasons = |proved| {
        ofuda::policy::specification_reasons(
            &package.policy(),
            &facts.public_fns_outside_spec_files,
            &records,
            proved,
        )
    };
    let missing: BTreeSet<_> = reasons(&ids)
        .into_iter()
        .map(|r| (r.code, r.subject.unwrap()))
        .collect();
    println!(
        "{}\t{} goals\t{} public functions",
        package.name(),
        ids.len(),
        records.len()
    );
    if mode.is_some() {
        let tests: BTreeSet<_> = package
            .program()
            .fns
            .iter()
            .filter(|f| f.test)
            .map(|f| f.name.to_string())
            .collect();
        for o in &generated.obligations.list {
            if replayed.contains(o.id.as_str()) {
                continue;
            }
            let kind = match o.item_kind {
                ItemKind::Function if tests.contains(&o.item) => "test",
                ItemKind::Function => "function",
                ItemKind::RefinementType => "refinement",
                ItemKind::SpecFn => "spec",
                ItemKind::Lemma => "lemma",
                ItemKind::Axiom => "axiom",
                ItemKind::Example => "example",
            };
            let location = package
                .location(o.span)
                .unwrap_or_else(|| "generated".to_owned());
            println!("open goal\t{}\t{kind}\t{location}", o.id);
        }
    }
    for reason in reasons(&replayed) {
        let key = (reason.code, reason.subject.unwrap());
        let why = if missing.contains(&key) {
            "missing"
        } else {
            "open"
        };
        println!("{}\t{}\t{}", key.0, why, key.1);
    }

    if package.name() != "iroha_config" {
        return;
    }
    let interpreter = Interpreter::new(package.program()).unwrap();
    let constants = interpreter.check_constants().unwrap();
    assert!(
        constants.ok() && constants.undecided.is_empty(),
        "{constants:?}"
    );
    let tests = interpreter.run_tests(&mut std::io::sink()).unwrap();
    let mut original = 0;
    let mut steps = 0;
    let mut checks = 0;
    let mut selected = 0;
    for test in &tests.tests {
        let name = test.name.to_string();
        let (n, held) = count(&name, test.passed(), &test.run);
        if pending.remove(name.as_str()) {
            original += 1;
            selected += held;
        }
        steps += n;
        checks += held;
    }
    assert!(
        pending.is_empty(),
        "open obligations outside the test inventory: {pending:?}"
    );
    println!("open items\t{original} original tests\t{selected} checks held");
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
    println!(
        "all cases\t{} tests\t{} examples\t{steps} steps\t{checks} checks held",
        tests.tests.len(),
        examples.examples.len()
    );
}
