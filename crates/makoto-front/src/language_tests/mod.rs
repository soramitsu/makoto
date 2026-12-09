//! Cross-check source elaboration, client-visible declarations and executed Core.
use super::*;
use makoto_interp::{CheckClass, Interpreter};
use std::collections::BTreeMap;
use std::io;

fn check(files: &[(&str, &str)]) -> Result<FrontOutput, Diagnostics> {
    let inputs: Vec<_> = files
        .iter()
        .map(|(name, text)| (*name, text.as_bytes()))
        .collect();
    check_package(
        &inputs,
        &Options {
            package: "probe".into(),
            ..Options::default()
        },
    )
}

#[track_caller]
fn accept(source: &str) -> FrontOutput {
    check(&[("src/main.mkt", source)]).unwrap_or_else(|d| panic!("{source}\n{d:?}"))
}

#[track_caller]
fn reject(source: &str, code: &str) {
    let Err(errors) = check(&[("src/main.mkt", source)]) else {
        panic!("accepted invalid source: {source}")
    };
    assert!(
        errors.iter().any(|e| e.code == code),
        "{source}\nexpected {code}: {errors:?}"
    );
}

fn execute(source: &str, status: u8) -> String {
    let output = accept(source);
    let interpreter = Interpreter::new(&output.program).unwrap();
    assert!(interpreter
        .check_constants()
        .unwrap()
        .inconsistencies
        .is_empty());
    let run = interpreter.run_entry(&mut io::sink()).unwrap();
    assert_eq!(run.exit_status, Some(status), "{:?}", run.run.outcome);
    assert!(run.run.contracts_ok(), "{:?}", run.run.violations);
    assert!(run.run.unknown.is_empty(), "{:?}", run.run.unknown);
    makoto_validate::pretty(&output.program)
}

fn rejected_items(prelude: &str, cases: &[(&str, &str)]) {
    let mut failures = vec![];
    for &(item, code) in cases {
        let source = format!("{prelude}\n{item}\nfn main() {{}}");
        match check(&[("src/main.mkt", &source)]) {
            Err(d) if d.iter().any(|error| error.code == code) => {}
            Err(d) => failures.push(format!("{item}: expected {code}, got {d:?}")),
            Ok(_) => failures.push(format!("{item}: expected {code}, but accepted")),
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

mod constants;
mod contracts;
mod diagnostics;
mod inference;
mod modules;
mod runtime;
mod typing;
