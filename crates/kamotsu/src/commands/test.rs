//! `kamotsu test [--native]`: establish the compiler's proofs, then run every `#[test]`
//! function and spec `example` with dynamic contract checks. With `--native`, compare with
//! a checked build of the generated test harnesses.

use super::{exit_for, Ctx, FAILURE, SUCCESS};
use crate::codes;
use crate::native::harness;
use makoto_base::{Diagnostic, Span};
use makoto_interp::{Interpreter, Outcome, Verdict};
use serde_json::json;

pub fn run(ctx: &Ctx, native: bool) -> i32 {
    let r = ctx.reporter;
    let Some(pkg) = ctx.load_for(crate::approval::Operation::test(native)) else { return FAILURE };
    let verified = match crate::compiler::check(ctx, &pkg) {
        Ok(verified) => verified,
        Err(status) => return status,
    };
    let p = verified.program();
    let interp = match Interpreter::new(p) {
        Ok(i) => i,
        Err(e) => {
            r.diagnostic(&Diagnostic::error(codes::INTERPRETER, Span::DUMMY, e.to_string()), &pkg.map);
            return FAILURE;
        }
    };
    let mut failed = 0;
    let tests = match interp.run_tests(&mut std::io::sink()) {
        Ok(t) => t,
        Err(e) => {
            r.diagnostic(&Diagnostic::error(codes::INTERPRETER, Span::DUMMY, e.to_string()), &pkg.map);
            return FAILURE;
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
            return FAILURE;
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

    if native {
        match harness::compare_all(&verified, &tests, &examples, &ctx.target().join("kamotsu/native"), r) {
            Ok(disagreements) => failed += disagreements,
            Err(d) => {
                ctx.diags(&d, &pkg.map);
                return exit_for(&d);
            }
        }
    }
    if failed == 0 {
        SUCCESS
    } else {
        FAILURE
    }
}

fn annotate(mut d: Diagnostic, run: &makoto_interp::Run) -> Diagnostic {
    match &run.outcome {
        Outcome::Fault(f) => d = d.with_note(format!("faulted: `{}`", f.id())),
        Outcome::ResourceLimit(l) => d = d.with_note(l.to_string()),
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
