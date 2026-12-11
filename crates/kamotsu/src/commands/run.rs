//! `kamotsu run`: establish the compiler's proofs, then execute the entry point in the
//! reference interpreter with dynamic contract checks. Standard output is the program's output.
//!
//! Exit status: the program's own status on a normal return; on a fault the status the checked
//! native build uses for that class (101 bounds, 102 overflow, 103 div_zero, 104 shift, 105
//! unreachable); 1 if a contract check failed; 3 on a resource limit.

use super::{Ctx, FAILURE, INFRASTRUCTURE};
use crate::codes;
use makoto_base::{Diagnostic, Span};
use makoto_interp::{FaultClass, Interpreter, Outcome};
use serde_json::json;
use std::io::Write;

pub fn fault_status(c: FaultClass) -> i32 {
    match c.name() {
        "bounds" => 101,
        "overflow" => 102,
        "div_zero" => 103,
        "shift" => 104,
        "variant" => 106,
        _ => 105,
    }
}

pub fn run(ctx: &Ctx) -> i32 {
    run_with(ctx, &super::interp::InterpOptions::default())
}

/// `kamotsu run` with the interpreter options of ch. 05 §11.3 (`--sched-seed`,
/// `--alloc-fail-at`, `--alloc-fail-seed`, `--world`).
pub fn run_with(ctx: &Ctx, options: &super::interp::InterpOptions) -> i32 {
    let r = ctx.reporter;
    if !options.is_default() {
        r.record("interpreter-options", options.to_json());
    }
    if let Some(status) = super::interp::refuse_unapplied(ctx, options) {
        return status;
    }
    let Some(pkg) = ctx.load_for(crate::approval::Operation::source("run")) else { return FAILURE };
    if pkg.manifest.library.is_some() {
        r.diagnostic(&Diagnostic::error(codes::SOURCE, Span::DUMMY, "a source library has no entry point; run a binary consumer or use kamotsu test"), &pkg.map);
        return FAILURE;
    }
    let verified = match crate::compiler::check(ctx, &pkg) {
        Ok(verified) => verified,
        Err(status) => return status,
    };
    let interp = match Interpreter::new(verified.program()) {
        Ok(i) => i,
        Err(e) => {
            r.diagnostic(&Diagnostic::error(codes::INTERPRETER, Span::DUMMY, e.to_string()), &pkg.map);
            return FAILURE;
        }
    };
    r.status("Interpreter", format!("running {}::main", pkg.name()));
    let mut out = std::io::stdout();
    let res = interp.run_entry_with_io(&mut std::io::stdin(), &mut out);
    let _ = out.flush();
    let entry = match res {
        Ok(e) => e,
        Err(e) => {
            r.diagnostic(&Diagnostic::error(codes::INTERPRETER, Span::DUMMY, e.to_string()), &pkg.map);
            return FAILURE;
        }
    };
    let run = &entry.run;
    for v in &run.violations {
        r.diagnostic(&Diagnostic::error(codes::CONTRACT_VIOLATION, v.span, format!("contract check `{}` failed", v.id)), &pkg.map);
    }
    for d in &run.domain_violations {
        r.diagnostic(&Diagnostic::error(codes::CONTRACT_VIOLATION, d.span, format!("specification evaluated outside its domain in `{}`: {}", d.item, d.reason)), &pkg.map);
    }
    let status = match &run.outcome {
        Outcome::Returned(_) => {
            let s = i32::from(entry.exit_status.unwrap_or(0));
            if run.contracts_ok() {
                s
            } else {
                FAILURE
            }
        }
        Outcome::Fault(f) => {
            r.diagnostic(&Diagnostic::error(codes::FAULT, f.span, format!("the program faulted: `{}`", f.id())), &pkg.map);
            fault_status(f.class)
        }
        Outcome::ResourceLimit(l) => {
            r.diagnostic(&Diagnostic::error(codes::INTERPRETER, Span::DUMMY, l.to_string()), &pkg.map);
            INFRASTRUCTURE
        }
        Outcome::Inconclusive(m) => {
            r.diagnostic(&Diagnostic::error(codes::INTERPRETER, Span::DUMMY, format!("inconclusive: {m}")), &pkg.map);
            INFRASTRUCTURE
        }
    };
    r.record("run", json!({ "exit_status": status, "unknown_checks": run.unknown.len() }));
    status
}
