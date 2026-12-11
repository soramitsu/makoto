//! `kamotsu test [--native]`: establish the compiler's proofs, then run every `#[test]`
//! function and spec `example` with dynamic contract checks. With `--native`, compare with
//! a checked build of the generated test harnesses. `kamotsu test --bounds` runs the same
//! loaded-package portion on each floor assignment ([`crate::bounds`]).

mod coverage;

use super::{exit_for, Ctx, FAILURE, SUCCESS};
use crate::codes;
use crate::native::harness;
use crate::package::Package;
use makoto_base::{Diagnostic, Span};
use makoto_interp::{Interpreter, Outcome, Verdict};
use serde_json::json;
use std::path::Path;

pub fn run(ctx: &Ctx, native: bool) -> i32 {
    run_with_report(ctx, native, None)
}

pub fn run_with_report(ctx: &Ctx, native: bool, report: Option<&Path>) -> i32 {
    run_with_options(ctx, native, report, &Options::default())
}

/// [0.2] The options of ch. 05 §11.3 beyond `--native` and coverage.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Options {
    /// `--sched-seed`, `--alloc-fail-at`, `--alloc-fail-seed`, `--world`.
    pub interp: super::interp::InterpOptions,
    /// `--sanitize` (with `--native`): also build the checked native tests with
    /// AddressSanitizer and ThreadSanitizer, as separate builds. Development only.
    pub sanitize: bool,
}

pub fn run_with_options(ctx: &Ctx, native: bool, report: Option<&Path>, options: &Options) -> i32 {
    if !options.interp.is_default() {
        ctx.reporter.record("interpreter-options", options.interp.to_json());
    }
    if let Some(status) = super::interp::refuse_unapplied(ctx, &options.interp) {
        return status;
    }
    let Some(pkg) = ctx.load_for(crate::approval::Operation::test(native)) else { return FAILURE };
    if let Err(stop) = run_loaded(ctx, &pkg, native, report) {
        return stop.status;
    }
    if options.sanitize {
        return sanitized(ctx, &pkg);
    }
    SUCCESS
}

/// `--sanitize`: the AddressSanitizer and ThreadSanitizer builds of the checked native tests.
/// They need sanitizer variants of the native recipe, which belong to the 0.2 host runtime;
/// a toolchain without them reports so as an infrastructure condition (exit 3) after the
/// ordinary native comparison passed, never as a verdict on the program.
fn sanitized(ctx: &Ctx, pkg: &Package) -> i32 {
    ctx.reporter.diagnostic(
        &Diagnostic::error(
            codes::NATIVE_UNAVAILABLE,
            Span::DUMMY,
            "`--sanitize` needs the AddressSanitizer and ThreadSanitizer variants of the native recipe, which this toolchain does not provide",
        )
        .with_note("the interpreted tests and the checked native comparison passed"),
        &pkg.map,
    );
    super::INFRASTRUCTURE
}

/// `kamotsu test --bounds`.
pub fn bounds(ctx: &Ctx, options: &crate::bounds::Options) -> i32 {
    crate::bounds::run(ctx, options)
}

/// The step of the loaded-package portion of `test` that stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stage {
    /// Ordinary linked `compiler::check`: goals, ledger, proofs, policy.
    Check,
    /// The interpreted tests and examples (and the native comparison).
    Test,
}

/// Why the loaded-package portion of `test` stopped: its diagnostics are reported already.
#[derive(Debug)]
pub(crate) struct Stop {
    pub stage: Stage,
    pub status: i32,
    pub reason: String,
}

/// Admit `pkg` with ordinary `compiler::check`, then run its tests and examples in the
/// interpreter (and natively with `native`). Nothing is written to either lock.
pub(crate) fn loaded(ctx: &Ctx, pkg: &Package, native: bool) -> Result<(), Stop> {
    run_loaded(ctx, pkg, native, None)
}

fn run_loaded(ctx: &Ctx, pkg: &Package, native: bool, report: Option<&Path>) -> Result<(), Stop> {
    let r = ctx.reporter;
    let stop = |stage, status, reason: String| Stop { stage, status, reason };
    let verified = match crate::compiler::check(ctx, pkg) {
        Ok(verified) => verified,
        Err(status) => {
            return Err(stop(Stage::Check, status, "the compiler did not admit the package".into()))
        }
    };
    let p = verified.program();
    let interp = match Interpreter::new(p) {
        Ok(i) => i,
        Err(e) => {
            r.diagnostic(&Diagnostic::error(codes::INTERPRETER, Span::DUMMY, e.to_string()), &pkg.map);
            return Err(stop(Stage::Test, FAILURE, e.to_string()));
        }
    };
    let interp = if report.is_some() { interp.with_coverage() } else { interp };
    let mut failed = 0;
    let tests = match interp.run_tests(&mut std::io::sink()) {
        Ok(t) => t,
        Err(e) => {
            r.diagnostic(&Diagnostic::error(codes::INTERPRETER, Span::DUMMY, e.to_string()), &pkg.map);
            return Err(stop(Stage::Test, FAILURE, e.to_string()));
        }
    };
    for c in &tests.constants.inconsistencies {
        failed += 1;
        r.diagnostic(&Diagnostic::error(codes::INTERPRETER, c.span, c.reason.clone()), &pkg.map);
    }
    for t in &tests.tests {
        let ok = t.passed();
        r.status("Interpreter", format!("test {} ... {}", t.name, if ok { "ok" } else { "FAILED" }));
        r.record("test", json!({ "name": t.name.to_string(), "mode": "interpreter", "passed": ok }));
        if !ok {
            failed += 1;
            let mut d = Diagnostic::error(codes::TEST_FAILED, p.fns[t.func.index()].span, format!("test `{}` failed", t.name));
            d = annotate(d, &t.run);
            r.diagnostic(&d, &pkg.map);
        }
    }
    let examples = match interp.run_examples(&mut std::io::sink()) {
        Ok(e) => e,
        Err(e) => {
            r.diagnostic(&Diagnostic::error(codes::INTERPRETER, Span::DUMMY, e.to_string()), &pkg.map);
            return Err(stop(Stage::Test, FAILURE, e.to_string()));
        }
    };
    for e in &examples.examples {
        let ok = e.passed();
        let ex = &p.examples[e.index];
        r.status("Interpreter", format!("example {} ({} {}) ... {}", e.name, p.func(ex.callee).name, if ex.positive { "==" } else { "!=" }, if ok { "ok" } else { "FAILED" }));
        r.record("example", json!({ "name": e.name.to_string(), "mode": "interpreter", "passed": ok }));
        if !ok {
            failed += 1;
            let mut d = Diagnostic::error(codes::EXAMPLE_FAILED, ex.span, format!("example `{}` failed in the interpreter", e.name));
            for c in e.checks.iter().filter(|c| c.verdict != Verdict::Holds) {
                d = d.with_note(format!("{}: {:?}", c.id, c.verdict));
            }
            if let Some(run) = &e.run {
                d = annotate(d, run);
            }
            r.diagnostic(&d, &pkg.map);
        }
    }
    let total = tests.tests.len() + examples.examples.len();
    r.status("Interpreter", format!("{} of {total} tests and examples passed", total - failed.min(total)));

    if let Some(path) = report {
        let coverage = interp.coverage().expect("coverage enabled for this interpreter");
        if let Err(error) = coverage::write(ctx, pkg, coverage.spans(), path, Path::new(".")) {
            let reason = format!("cannot write coverage report {}: {error}", path.display());
            r.diagnostic(&Diagnostic::error(codes::IO, Span::DUMMY, &reason), &pkg.map);
            return Err(stop(Stage::Test, FAILURE, reason));
        }
    }

    if native {
        match harness::compare_all(&verified, &tests, &examples, &ctx.target().join("kamotsu/native"), r) {
            Ok(disagreements) => failed += disagreements,
            Err(d) => {
                ctx.diags(&d, &pkg.map);
                let reason = d.iter().next().map_or_else(String::new, |d| d.message.clone());
                return Err(stop(Stage::Test, exit_for(&d), reason));
            }
        }
    }
    if failed == 0 {
        Ok(())
    } else {
        Err(stop(Stage::Test, FAILURE, format!("{failed} of {total} tests and examples failed")))
    }
}

fn annotate(mut d: Diagnostic, run: &makoto_interp::Run) -> Diagnostic {
    match &run.outcome {
        Outcome::Fault(f) => d = d.with_note(format!("faulted: `{}`", f.id())),
        Outcome::ResourceLimit(l) => d = d.with_note(l.to_string()),
        Outcome::Inconclusive(m) => d = d.with_note(format!("inconclusive: {m}")),
        Outcome::Returned(_) => {}
    }
    for v in run.violations.iter().take(5) {
        d = d.with_note(format!("contract check `{}` failed", v.id));
    }
    for v in run.domain_violations.iter().take(5) {
        d = d.with_note(format!("ill-defined specification in `{}`: {}", v.item, v.reason));
    }
    d
}
