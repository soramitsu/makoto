//! The seven acceptance programs of `kotowari/06-bootstrap.md` §4, as real packages under
//! `tests/packages/`: each is checked and lowered, validated, run in the reference interpreter
//! with contracts checked dynamically (harness `main`, `#[test]`s and `example`s), and lowered
//! twice to byte-identical canonical Core.

mod common;

use common::*;
use makoto_interp::{Interpreter, Outcome, Verdict};

struct Expect {
    name: &'static str,
    output: &'static [u8],
    exit: u8,
    tests: usize,
    examples: usize,
}

fn run_package(e: &Expect) {
    let out = match check_package_dir(e.name) {
        Ok(o) => o,
        Err((d, sm)) => panic!("package `{}` was rejected:\n{}", e.name, d.render(&sm)),
    };
    let p = &out.program;
    makoto_validate::validate(p).expect("validated Core");

    // Determinism: a second run gives byte-identical canonical Core.
    let again = check_package_dir(e.name).ok().unwrap();
    assert_eq!(p.to_canonical_json().unwrap(), again.program.to_canonical_json().unwrap(), "{}: Core is not deterministic", e.name);

    let interp = Interpreter::new(p).unwrap();
    let mut sink = Vec::new();
    let r = interp.run_entry(&mut sink).unwrap();
    assert!(matches!(r.run.outcome, Outcome::Returned(_)), "{}: main did not return: {:?}", e.name, r.run.outcome);
    assert_eq!(String::from_utf8_lossy(&sink), String::from_utf8_lossy(e.output), "{}: output", e.name);
    assert_eq!(r.exit_status, Some(e.exit), "{}: exit status", e.name);
    assert!(r.run.contracts_ok(), "{}: contract violations in main: {:#?}\n{:#?}", e.name, r.run.violations, r.run.domain_violations);
    assert!(r.run.unknown.is_empty(), "{}: unknown checks in main: {:#?}", e.name, r.run.unknown);
    assert!(r.run.stats.held > 0, "{}: no contract was checked", e.name);

    let tests = interp.run_tests(&mut Vec::new()).unwrap();
    assert!(tests.constants.ok());
    assert_eq!(tests.tests.len(), e.tests, "{}: number of tests", e.name);
    for t in &tests.tests {
        assert!(t.passed(), "{}: test {} failed: {:?}\n{:#?}\n{:#?}", e.name, t.name, t.run.outcome, t.run.violations, t.run.domain_violations);
        assert!(t.run.unknown.is_empty(), "{}: test {}: unknown checks {:#?}", e.name, t.name, t.run.unknown);
    }

    let ex = interp.run_examples(&mut Vec::new()).unwrap();
    assert_eq!(ex.examples.len(), e.examples, "{}: number of examples", e.name);
    for x in &ex.examples {
        assert!(
            x.passed(),
            "{}: example {} failed: {:#?}\nrun: {:#?}\n{:#?}",
            e.name,
            x.name,
            x.checks,
            x.run.as_ref().map(|r| (&r.outcome, &r.violations)),
            x.domain_violations
        );
        assert!(x.checks.iter().all(|c| c.verdict == Verdict::Holds));
    }
    // Every public exec function has its contract in a spec file.
    assert!(out.public_without_contract.is_empty(), "{}: {:?}", e.name, out.public_without_contract);
    assert_eq!(out.examples.len(), e.examples);
}

#[test]
fn search() {
    run_package(&Expect { name: "search", output: b"3\nnone\n0\n5\nnone\nfound at 4\n", exit: 0, tests: 3, examples: 5 });
}

#[test]
fn transfer() {
    run_package(&Expect {
        name: "transfer",
        output: b"true 70 50\nfalse 70 50\nfalse 70 18446744073709551614\n",
        exit: 0,
        tests: 2,
        examples: 4,
    });
}

#[test]
fn codec() {
    run_package(&Expect { name: "codec", output: b"48879\n52 18\n", exit: 0, tests: 2, examples: 6 });
}

#[test]
fn fill() {
    run_package(&Expect { name: "fill", output: b"0 7 7 7 \n0 7 7 7 \n3 3 7 7 \n", exit: 0, tests: 2, examples: 4 });
}

#[test]
fn divrem() {
    run_package(&Expect {
        name: "divrem",
        output: b"-3\n-1\n-3\n1\nundefined\nundefined\nundefined\n",
        exit: 0,
        tests: 2,
        examples: 7,
    });
}

#[test]
fn mask() {
    run_package(&Expect { name: "mask", output: b"61455\n61680\n", exit: 0, tests: 1, examples: 2 });
}

#[test]
fn ledger() {
    run_package(&Expect { name: "ledger", output: b"true\n70\n50\n30\nfalse\n", exit: 0, tests: 2, examples: 3 });
}
