//! `kamotsu test [--native]`: establish the compiler's proofs, then run every `#[test]`
//! function and spec `example` with dynamic contract checks. With `--native`, compare with
//! a checked build of the generated test harnesses. `kamotsu test --bounds` runs the same
//! loaded-package portion on each floor assignment ([`crate::bounds`]).

mod coverage;

use super::{exit_for, Ctx, FAILURE, SUCCESS};
use crate::codes;
use crate::native::harness;
use crate::package::Package;
use crate::report::Format;
use makoto_base::{Diagnostic, Span};
use makoto_core::{Func, LocalOrigin, Program, TypeDef};
use makoto_interp::{ExampleDifference, Interpreter, Outcome, SpecValue, Verdict};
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
    if options.sanitize && (!native || ctx.request.expect.is_some()) {
        ctx.reporter.diagnostic(
            &Diagnostic::error(codes::USAGE, Span::DUMMY, "sanitizers require --native and cannot use a test-native approval that omits the sanitizer runtimes"),
            &makoto_base::SourceMap::new(),
        );
        return super::USAGE;
    }
    if ctx.reporter.format() == Format::Json && !options.interp.is_default() {
        ctx.reporter.record("interpreter-options", options.interp.to_json());
    }
    let Some(pkg) = ctx.load_for(crate::approval::Operation::test(native)) else { return FAILURE };
    if let Err(stop) = run_loaded(ctx, &pkg, native, report, options) {
        return stop.status;
    }
    SUCCESS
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
    run_loaded(ctx, pkg, native, None, &Options::default())
}

fn run_loaded(ctx: &Ctx, pkg: &Package, native: bool, report: Option<&Path>, options: &Options) -> Result<(), Stop> {
    let r = ctx.reporter;
    let records = r.format() == Format::Json;
    let stop = |stage, status, reason: String| Stop { stage, status, reason };
    let verified = match crate::compiler::check(ctx, pkg) {
        Ok(verified) => verified,
        Err(status) => {
            return Err(stop(Stage::Check, status, "the compiler did not admit the package".into()))
        }
    };
    let p = verified.program();
    let opts = options.interp.run_options().map_err(|e| {
        r.diagnostic(&Diagnostic::error(codes::INTERPRETER, Span::DUMMY, &e), &pkg.map);
        stop(Stage::Test, super::INFRASTRUCTURE, e)
    })?;
    let interp = match Interpreter::new(p) {
        Ok(i) => i.with_run_options(opts),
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
        if records {
            r.record("test", json!({ "name": t.name.to_string(), "mode": "interpreter", "passed": ok, "allocations": t.run.allocations, "tasks_spawned": t.run.tasks_spawned }));
        }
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
        let f = p.func(ex.callee);
        let contract = if ex.positive { "admits" } else { "forbids" };
        let status = if ok { "ok" } else { "FAILED" };
        let matched = if e.stated_outcome_matches == Some(true) { ", observed the same outcome" } else { "" };
        r.status("Interpreter", format!("example {} ({} contract {contract} the stated outcome{matched}) ... {status}", e.name, f.name));
        let difference = e.difference.as_ref().and_then(|diff| {
            let (path, stated, observed) = describe_difference(p, f, diff);
            r.status("Interpreter", format!("  {path} differs. Stated {stated}, observed {observed}. Use assert in a #[test] to require an exact outcome."));
            records.then(|| json!({ "path": path, "stated": stated, "observed": observed }))
        });
        if records {
            r.record("example", json!({
                "name": e.name.to_string(), "mode": "interpreter", "passed": ok,
                "contract": contract, "stated_outcome_matches": e.stated_outcome_matches, "difference": difference,
                "allocations": e.run.as_ref().map(|r| r.allocations), "tasks_spawned": e.run.as_ref().map(|r| r.tasks_spawned)
            }));
        }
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

    // A missing host response or incomplete execution cannot serve as the
    // reference for a native comparison, even if another test finished.
    let mut runs = tests.tests.iter().map(|t| &t.run)
        .chain(examples.examples.iter().filter_map(|e| e.run.as_ref()));
    if runs.any(|run| !run.conformance.is_empty()
        || matches!(run.outcome, Outcome::Inconclusive(_))) {
        return Err(stop(Stage::Test, super::INFRASTRUCTURE, "incomplete interpreter run".into()));
    }

    if native {
        let work = ctx.target().join("kamotsu/native");
        let explain = |d: makoto_base::Diagnostics| {
            ctx.diags(&d, &pkg.map);
            let reason = d.iter().next().map_or_else(String::new, |d| d.message.clone());
            stop(Stage::Test, exit_for(&d), reason)
        };
        let world = options.interp.world.as_ref().map(|(_, w)| makoto_cgen::TestWorld {
            env: &w.env,
            args: &w.args,
            steady_ms: &w.steady_ms,
            unix_ms: &w.unix_ms,
            random: &w.random,
        });
        if world.is_some() {
            r.status("Native", "using --world for arguments, environment, clock readings and random bytes");
        }
        failed += harness::compare(&verified, &tests, &examples, &work, r, None, world).map_err(explain)?;
        if failed == 0 && options.sanitize {
            use makoto_cgen::recipe::Sanitizer;
            // A skipped case or an empty suite fails sanitizer qualification (ch. 05 §11.3),
            // but only after both instrumented builds have run every case that has a native
            // harness: ThreadSanitizer also runs when the AddressSanitizer pass skipped one.
            let mut incomplete = None;
            for san in [Sanitizer::Address, Sanitizer::Thread] {
                let (disagreements, refusal) = harness::compare_cases(&verified, &tests, &examples, &work, r, Some(san), world).map_err(explain)?;
                failed += disagreements;
                incomplete = incomplete.or(refusal);
            }
            if let Some(refusal) = incomplete {
                return Err(explain(refusal));
            }
        }
    }
    if failed == 0 {
        Ok(())
    } else {
        Err(stop(Stage::Test, FAILURE, format!("{failed} of {total} tests and examples failed")))
    }
}

/// Show a single differing component, even when the example updates a large buffer.
fn describe_difference(p: &Program, f: &Func, diff: &ExampleDifference) -> (String, String, String) {
    use SpecValue as V;
    let mut path = match diff.parameter {
        None => "result".to_string(),
        Some(i) => match &f.locals[f.params[i].local.index()].origin {
            LocalOrigin::Source { name, .. } => format!("final {name}"),
            LocalOrigin::Temp(_) => format!("final argument {}", i + 1),
        },
    };
    let mut a = &diff.stated;
    let Some(mut b) = diff.observed.as_ref() else {
        return (path, describe_value(p, a), "missing referent".into());
    };
    loop {
        let (xs, ys) = match (a, b) {
            (V::Option(Some(x)), V::Option(Some(y))) if matches!(**x, V::Seq(_) | V::Struct(..) | V::Variant(..) | V::Option(_)) => {
                path.push_str(".Some");
                a = x;
                b = y;
                continue;
            }
            (V::Seq(xs), V::Seq(ys)) if xs.len() != ys.len() => {
                return (format!("{path}.len()"), xs.len().to_string(), ys.len().to_string());
            }
            (V::Seq(xs), V::Seq(ys)) | (V::Struct(_, xs), V::Struct(_, ys)) => (xs, ys),
            (V::Variant(_, k, xs), V::Variant(_, l, ys)) if k == l => (xs, ys),
            _ => break,
        };
        let Some(i) = xs.iter().zip(ys.iter()).position(|(x, y)| x != y) else { break };
        match a {
            V::Struct(t, _) => {
                let TypeDef::Struct(s) = p.ty(*t) else { break };
                path.push_str(&format!(".{}", s.fields[i].name));
            }
            _ => path.push_str(&format!("[{i}]")),
        }
        a = &xs[i];
        b = &ys[i];
    }
    (path, describe_value(p, a), describe_value(p, b))
}

fn describe_value(p: &Program, value: &SpecValue) -> String {
    use SpecValue as V;
    match value {
        V::Unit => "()".into(),
        V::Bool(b) => b.to_string(),
        V::Int(n) => n.to_string(),
        V::Option(None) => "None".into(),
        V::Option(Some(x)) => format!("Some({})", describe_value(p, x)),
        V::Enum(t, k) | V::Variant(t, k, _) => match p.ty(*t) {
            TypeDef::Enum(e) => format!("{}::{}", e.name.name, e.variants[*k as usize]),
            _ => "unknown variant".into(),
        },
        V::Struct(t, _) => p.ty(*t).name().to_string(),
        V::Seq(xs) => format!("sequence of length {}", xs.len()),
        V::Map(xs) => format!("map of size {}", xs.len()),
        V::Set(xs) => format!("set of size {}", xs.len()),
        V::Opaque(kind, id) => format!("{kind:?}({id})"),
    }
}

fn annotate(mut d: Diagnostic, run: &makoto_interp::Run) -> Diagnostic {
    match &run.outcome {
        Outcome::Fault(f) => d = d.with_note(format!("faulted: `{}`", f.id())),
        Outcome::ResourceLimit(l) => d = d.with_note(l.to_string()),
        Outcome::Inconclusive(m) => d = d.with_note(format!("inconclusive: {m}")),
        Outcome::Returned(_) => {}
    }
    for v in run.conformance.iter().take(5) {
        d = d.with_note(format!("Core conformance failure in `{}`: {}", v.item, v.reason));
    }
    for v in run.violations.iter().take(5) {
        d = d.with_note(format!("contract check `{}` failed", v.id));
    }
    for v in run.domain_violations.iter().take(5) {
        d = d.with_note(format!("ill-defined specification in `{}`: {}", v.item, v.reason));
    }
    d
}
