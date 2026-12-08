//! Regression for the checked package suite and the full executable workload.

use crate::commands::Ctx;
use crate::native;
use crate::report::Reporter;
use makoto_cgen::Mode;
use makoto_interp::Interpreter;
use std::fmt::Write;
use std::fs;
use std::io;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

// Source lines containing executable statements. An omitted, additional or
// duplicated LCOV row must fail the regression even when the totals agree.
const MAIN: &[u32] = &[7, 8, 9, 18, 19, 20, 26, 27, 29, 34, 35, 36, 43, 44, 45];
const MAP: &[u32] = &[2, 3, 10, 11, 12, 13, 14, 20, 21, 22, 28, 29, 30];

fn assert_report(path: &Path, full_entry: bool) {
    let mut expected = String::new();
    for (file, lines) in [("main.mkt", MAIN), ("map.mkt", MAP)] {
        writeln!(expected, "SF:examples/parallel-map/src/{file}").unwrap();
        let mut hits = 0;
        for &line in lines {
            let hit = full_entry || file == "map.mkt" || ![7, 8, 9].contains(&line);
            writeln!(expected, "DA:{line},{}", u8::from(hit)).unwrap();
            hits += usize::from(hit);
        }
        writeln!(expected, "LF:{}\nLH:{hits}\nend_of_record", lines.len()).unwrap();
    }
    assert_eq!(fs::read_to_string(path).unwrap(), expected);
}

fn qualify(compare_native: bool) {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/parallel-map");
    let work = native::WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = work.path().join("examples/parallel-map");
    fs::create_dir_all(root.join("src")).unwrap();
    fs::copy(source.join("Kamotsu.toml"), root.join("Kamotsu.toml")).unwrap();
    for file in fs::read_dir(source.join("src")).unwrap() {
        let file = file.unwrap();
        fs::copy(file.path(), root.join("src").join(file.file_name())).unwrap();
    }
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root.clone(), &reporter);
    let package = crate::load(&root).unwrap_or_else(|err| panic!("{:?}", err.diagnostics));
    let verified =
        crate::compiler::check(&ctx, &package).expect("static proof must pass before execution");
    let interpreter = Interpreter::new(verified.program())
        .unwrap()
        .with_coverage();
    let tests = interpreter.run_tests(&mut io::sink()).unwrap();
    let examples = interpreter.run_examples(&mut io::sink()).unwrap();
    assert!(
        tests.constants.inconsistencies.is_empty() && examples.constants.inconsistencies.is_empty()
    );
    assert_eq!((tests.tests.len(), examples.examples.len()), (4, 2));
    assert!(tests.tests.iter().all(|test| test.passed()));
    assert!(examples.examples.iter().all(|example| example.passed()));

    let suite = work.path().join("parallel-map.info");
    super::write(
        &ctx,
        &package,
        interpreter.coverage().unwrap().spans(),
        &suite,
        work.path(),
    )
    .unwrap();
    assert_report(&suite, false);

    // The proof above establishes the loop invariants. Rechecking each full
    // quantified prefix on every iteration would make this 65,535-word run quadratic.
    let interpreter = interpreter.with_contract_checking(false);
    let started = Instant::now();
    let entry = interpreter.run_entry(&mut io::sink()).unwrap();
    eprintln!("65,535-word entry completed in {:?}", started.elapsed());
    assert_eq!(entry.exit_status, Some(0), "{:?}", entry.run.outcome);
    assert!(entry.run.output.is_empty());
    let full = work.path().join("parallel-map-full.info");
    super::write(
        &ctx,
        &package,
        interpreter.coverage().unwrap().spans(),
        &full,
        work.path(),
    )
    .unwrap();
    assert_report(&full, true);

    if compare_native {
        let recipe = native::recipe().expect("requires the measured native Clang recipe");
        let built = native::build(
            &verified,
            Mode::Release,
            &recipe,
            &work.path().join("native"),
        )
        .unwrap();
        let result = Command::new(built.path).output().unwrap();
        assert_eq!(result.status.code(), entry.exit_status.map(i32::from));
        assert_eq!(result.stdout, entry.run.output);
        assert!(result.stderr.is_empty());
    } else if let Some(dir) = std::env::var_os("KAMOTSU_PARALLEL_MAP_COVERAGE_DIR") {
        let dir = Path::new(&dir);
        fs::create_dir_all(dir).unwrap();
        for report in [suite, full] {
            crate::commands::write_atomic(
                &dir.join(report.file_name().unwrap()),
                &fs::read(report).unwrap(),
            )
            .unwrap();
        }
    }
}

#[test]
fn parallel_map_full_entry_coverage() {
    qualify(false);
}

#[test]
#[ignore = "requires the measured native Clang recipe for the host"]
fn parallel_map_full_entry_matches_native() {
    qualify(true);
}
