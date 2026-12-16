//! Require every executed specification check to finish within the default
//! interpreter budget. This is a diagnostic on the pinned corpus, independent
//! of proof coverage and the ordinary test command's treatment of unknowns.
use kamotsu::{commands::Ctx, Reporter};
use makoto_interp::{Interpreter, Run};
use std::path::PathBuf;

fn held(name: impl std::fmt::Display, passed: bool, run: &Run) -> u64 {
    let stats = run.stats;
    assert!(
        passed
            && stats.failed == 0
            && stats.unknown == 0
            && stats.ill_defined == 0
            && stats.unexplored_ghost_branches == 0,
        "{name}: {stats:?}, first unknown: {:?}",
        run.unknown.first()
    );
    stats.held
}

fn main() {
    let root = PathBuf::from(
        std::env::args_os()
            .nth(1)
            .expect("expected the exported closure"),
    );
    for (name, cases, checks) in [("toml", 227, 139_756), ("iroha_config_base", 250, 146_625)] {
        let reporter = Reporter::silent();
        let ctx = Ctx::new(root.join(name), &reporter);
        let package = ctx.load().expect("cannot load package");
        let interpreter =
            Interpreter::new(package.program()).expect("cannot initialize interpreter");
        let tests = interpreter
            .run_tests(&mut std::io::sink())
            .expect("test run failed");
        let examples = interpreter
            .run_examples(&mut std::io::sink())
            .expect("example run failed");
        assert_eq!(tests.tests.len() + examples.examples.len(), cases, "{name}");
        let mut count = 0;
        for test in tests.tests {
            count += held(&test.name, test.passed(), &test.run);
        }
        for example in examples.examples {
            let run = example.run.as_ref().expect("example did not execute");
            count += held(&example.name, example.passed(), run);
        }
        assert_eq!(count, checks, "{name} check count changed");
        println!("{name} passed {cases} cases with {count} checks held and no unknowns");
    }
}
