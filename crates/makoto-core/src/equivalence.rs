//! Equivalence of two entries in the same obligation-checked Core program.
//!
//! The caller must first validate Core and discharge its source obligations.
//! In particular, loop fusion depends on the original vector capacity proofs.
//! Success yields the reproducible method, scope and evidence statistics.
//! Recompute them from the program to check a saved claim. An error can mean
//! a real difference, an unsupported operation, or an exhausted proof budget.

mod bdd;
mod control;
pub mod lean;
mod scalar;
mod semantic;
pub(crate) use semantic::{check_laws, prove_relation};
#[cfg(test)]
mod tests;
mod word;

use crate::{FnId, ParamMode, Program, Ty, TypeDef};
use serde_json::{json, Value as Json};

pub const FULL_STATE_METHOD: &str = semantic::METHOD;
const STATE_SCOPE: &str = "equal return values and complete final values of all mutable arguments on every well-typed input";

/// The automatic policy always compares the full state of mutable arguments.
/// Only explicit ReturnValue and Observational requests may omit a final write.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode<'a> {
    /// Try the established all-input proof methods in order.
    Auto,
    /// Canonical executable Core syntax of the complete rooted call graph.
    Syntactic,
    /// Normalize local slots and complementary terminal guards.
    Structural,
    /// Check scalar regions and overflow in matching control flow.
    Scalar,
    /// Check corresponding conditional regions, including early exits.
    ControlFlow,
    /// Check a loop rewrite or prove paired loop induction with opaque calls.
    Loop,
    /// Compare the complete return, ignoring final mutable argument values.
    ReturnValue,
    /// Compare the complete return and every final mutable argument.
    FullState,
    /// Compare the return and these mutable paths, e.g. `0`, `1.data.3`.
    Observational(&'a [String]),
}

/// Also used by the learner to check a single entry before synthesis.
pub fn matching_signature(p: &Program, teacher: FnId, target: FnId) -> Result<(), String> {
    let entry = |id: FnId| p.fns.get(id.index()).ok_or("unknown Core function");
    let (a, b) = (entry(teacher)?, entry(target)?);
    if !a.requires.is_empty() || !b.requires.is_empty() {
        return Err("general learning needs functions without preconditions".into());
    }
    if a.ret != b.ret || a.params.len() != b.params.len() {
        return Err("learning needs matching parameter and result types".into());
    }
    if a.params.is_empty() {
        return Err("learning needs at least one input".into());
    }
    for (u, v) in a.params.iter().zip(&b.params) {
        if u.mode != v.mode || a.locals[u.local.index()].ty != b.locals[v.local.index()].ty {
            return Err("learning needs matching parameter types and modes".into());
        }
        if v.mode == ParamMode::Ghost {
            return Err("learning requires executable parameters".into());
        }
    }
    Ok(())
}

fn inputs(p: &Program, a: FnId, b: FnId) -> Result<Vec<usize>, String> {
    if a == b {
        return Err("equivalence needs two distinct functions".into());
    }
    matching_signature(p, a, b)?;
    Ok(p.func(a)
        .params
        .iter()
        .enumerate()
        .filter_map(|(i, arg)| (arg.mode == ParamMode::RefMut).then_some(i))
        .collect())
}

/// Compare two checked entries on all well-typed inputs. Selecting a specific
/// method never falls back to a proof with a different observation boundary.
pub fn prove(p: &Program, a: FnId, b: FnId, mode: Mode<'_>) -> Result<Json, String> {
    let mutable = inputs(p, a, b)?;
    let stateful = !mutable.is_empty();
    if stateful && matches!(mode, Mode::Scalar | Mode::ControlFlow) {
        return Err("scalar and control-flow modes require value or shared inputs".into());
    }
    let structural = || structure(p, a, b, &mutable);
    let full = || symbolic(p, a, b, &mutable, semantic::Scope::Full);
    // Fall back to paired induction only if a loop was actually reached.
    // Preserve the existing methods and evidence when they apply.
    let inductive = || {
        let mut proof = full()?;
        proof.get("inductive_loops")?;
        proof["method"] = json!("core-inductive-loop-v1");
        Some(proof)
    };
    let result = match mode {
        Mode::Auto if stateful => structural().or_else(full),
        Mode::Auto => identity(p, a, b)
            .or_else(|| scalars(p, a, b))
            .or_else(|| control::prove(p, a, b).map(branches))
            .or_else(|| loops(p, a, b, true))
            .or_else(|| reordered(p, a, b, Policy::Exact))
            .or_else(|| reordered(p, a, b, Policy::Failures))
            .or_else(inductive),
        Mode::Syntactic => {
            let mut report = identity(p, a, b);
            if let Some(r) = &mut report {
                if stateful {
                    r["mutable_parameters"] = json!(mutable);
                    r["scope"] = json!(STATE_SCOPE);
                }
            }
            report
        }
        Mode::Structural => structural(),
        Mode::Scalar => scalars(p, a, b),
        Mode::ControlFlow => crate::control_model(p, a)
            .zip(crate::control_model(p, b))
            .and_then(|(left, right)| control::align(left, right))
            .map(branches),
        Mode::Loop if stateful => inductive(),
        Mode::Loop => loops(p, a, b, false)
            .or_else(|| reordered(p, a, b, Policy::Fusion))
            .or_else(inductive),
        Mode::ReturnValue => symbolic(p, a, b, &mutable, semantic::Scope::ReturnValue),
        Mode::FullState if !stateful => {
            return Err("semantic state comparison requires at least one mutable parameter".into())
        }
        Mode::FullState => full(),
        Mode::Observational(paths) => {
            symbolic(p, a, b, &mutable, semantic::Scope::Observational(paths))
        }
    };
    result.ok_or_else(|| match mode {
        Mode::Auto | Mode::FullState if stateful => "all-input equivalence unproved: normalized executable transitions differ or the semantic proof is unsupported".into(),
        Mode::Auto => "all-input equivalence unproved: executable Core differs and scalar, control or loop equivalence could not be established".into(),
        Mode::Observational(_) => "all-input equivalence unproved: invalid observation path, mismatched observations or unsupported symbolic execution".into(),
        _ => "all-input equivalence unproved: functions differ or the selected method cannot establish equality".into()
    })
}

/// Separate, conditional proof domain for successful allocation schedules.
/// Never enabled by all-input comparison. Mutable signatures are ineligible.
pub fn prove_on_success(p: &Program, a: FnId, b: FnId) -> Result<Json, String> {
    if !inputs(p, a, b)?.is_empty() {
        return Err("allocation-conditional comparison does not support mutable parameters".into());
    }
    if let Some(proof) = reordered(p, a, b, Policy::Successful) {
        return Ok(proof);
    }
    let mut strict = prove(p, a, b, Mode::Auto)?;
    strict["domain"] = json!("all-success");
    strict["allocation"] = json!("successful");
    strict["observations"] = json!("return-values");
    strict["scope"] =
        json!("equal returned values whenever all reservations on both executions succeed");
    Ok(strict)
}

fn identity(p: &Program, a: FnId, b: FnId) -> Option<Json> {
    // Inspect every executable statement, including unreachable branches.
    // Only allocation-free entries may use the pure model for mutable state.
    // Keep the vector format for Vec and Result<Vec, AllocError> even
    // when the entry returns its input without performing an allocation.
    let vector = match &p.func(a).ret {
        Ty::Vec(_) => true,
        Ty::Enum(id) => matches!(p.ty(*id), TypeDef::Enum(e)
            if e.name.module == "prelude" && e.variants == ["Ok", "Err"]
                && matches!(e.payload(0), [Ty::Vec(_)])),
        _ => false,
    };
    let mutable = p
        .func(a)
        .params
        .iter()
        .any(|arg| arg.mode == ParamMode::RefMut);
    let encode = if mutable
        || (!vector && crate::pure_call_closure(p, a) && crate::pure_call_closure(p, b))
    {
        crate::contract_model_bytes
    } else {
        crate::vector_model_bytes
    };
    let left = encode(p, a)?;
    (left == encode(p, b)?).then(|| json!({
        "method":"core-identity-v1","status":"proved","domain":"all",
        "scope":"identical executable Core on all well-typed inputs with the same allocation outcomes",
        "canonical_bytes":left.len()
    }))
}

fn structure(p: &Program, a: FnId, b: FnId, mutable: &[usize]) -> Option<Json> {
    let (left, right) = (crate::state_model(p, a)?, crate::state_model(p, b)?);
    (left.bytes == right.bytes).then(|| {
        json!({
            "method":"core-state-v1", "status":"proved","domain":"all",
            "scope":STATE_SCOPE,"mutable_parameters":mutable,
            "teacher_inverted_guards":left.inverted_guards,
            "candidate_inverted_guards":right.inverted_guards,
            "functions":left.functions,"canonical_bytes":left.bytes.len()
        })
    })
}

fn scalars(p: &Program, a: FnId, b: FnId) -> Option<Json> {
    let stats = scalar::prove(p, a, b)?;
    Some(json!({
        "method":"core-scalar-v1","status":"proved","domain":"all",
        "scope":"equal scalar computations and overflow conditions in matching executable control flow on all well-typed inputs with the same allocation outcomes",
        "functions":stats.functions,"regions":stats.regions,"symbolic_regions":stats.symbolic_regions,
        "decision_nodes":stats.decision_nodes,"skeleton_bytes":stats.skeleton_bytes,
    }))
}

fn branches(stats: control::Stats) -> Json {
    json!({
        "method":"core-control-v1","status":"proved","domain":"all",
        "scope":"equal branch transitions, returns and overflow conditions on all well-typed inputs with matching effects and allocation outcomes",
        "functions":stats.functions,"regions":stats.regions,"symbolic_regions":stats.symbolic_regions,
        "decision_nodes":stats.decision_nodes,"skeleton_bytes":stats.skeleton_bytes,
        "teacher_branches":stats.teacher_branches,"candidate_branches":stats.candidate_branches,
        "return_guards":stats.return_guards,
    })
}

fn symbolic(
    p: &Program,
    a: FnId,
    b: FnId,
    mutable: &[usize],
    scope: semantic::Scope<'_>,
) -> Option<Json> {
    use semantic::Scope;
    let stats = semantic::prove(p, a, b, scope)?;
    let mut proof = json!({
        "status":"proved","domain":"all",
        "input_coordinates":stats.input_coordinates,"opaque_helpers":stats.helpers,
        "matched_calls":stats.calls,"return_paths":stats.paths,"decision_nodes":stats.decision_nodes
    });
    stats.report_loops(&mut proof);
    match scope {
        Scope::Full => {
            proof["method"] = json!(FULL_STATE_METHOD);
            proof["scope"] = json!(STATE_SCOPE);
            proof["mutable_parameters"] = json!(mutable);
        }
        Scope::ReturnValue => {
            proof["method"] = json!("core-return-value-v1");
            proof["scope"] = json!(
                "equal return values on every well-typed input, excluding final mutable state"
            );
            proof["ignored_mutable_parameters"] = json!(mutable);
        }
        Scope::Observational(paths) => {
            proof["method"] = json!("core-observational-v1");
            proof["observations"] = json!(paths);
            proof["scope"] = json!(format!("equal return values and final values at {} on every well-typed input, excluding other state", paths.join(", ")));
        }
    }
    Some(proof)
}

#[derive(Clone, Copy)]
enum Policy {
    Exact,
    Fusion,
    Successful,
    Failures,
}

fn reordered(p: &Program, teacher: FnId, target: FnId, policy: Policy) -> Option<Json> {
    let success = matches!(policy, Policy::Successful);
    let elide = matches!(policy, Policy::Failures);
    let model = |root| {
        if elide {
            crate::fusion_model_with_failures(p, root)
        } else {
            crate::fusion_model(p, root, success)
        }
    };
    let a = model(teacher)?;
    let b = model(target)?;
    let dependent = a
        .rewrites
        .iter()
        .chain(&b.rewrites)
        .any(|r| r.dependencies != 0);
    let nested = a.rewrites.iter().chain(&b.rewrites).any(|r| r.depth > 1);
    let fusion = !a.rewrites.is_empty() || !b.rewrites.is_empty();
    if matches!(policy, Policy::Fusion) && !fusion {
        return None;
    }
    if (elide || !fusion) && a.reservations == 0 && b.reservations == 0 {
        return None;
    }
    let stats = control::align(a.control, b.control)?;
    let method = if dependent {
        "core-dependent-fusion-v1"
    } else if nested {
        "core-nested-fusion-v1"
    } else if elide {
        "core-allocation-v1"
    } else if fusion {
        "core-fusion-v1"
    } else {
        "core-reserve-v1"
    };
    let mut report = json!({
        "method":method,
        "status":"proved","domain":if success {"all-success"} else {"all"},
        "scope":if success {"equal returned values whenever all reservations on both executions succeed"}else{"equal independent loop reductions on all well-typed inputs with matching effects and allocation outcomes"},
        "functions":stats.functions,"regions":stats.regions,"symbolic_regions":stats.symbolic_regions,
        "decision_nodes":stats.decision_nodes,"skeleton_bytes":stats.skeleton_bytes,
        "teacher_branches":stats.teacher_branches,"candidate_branches":stats.candidate_branches,
        "return_guards":stats.return_guards,
        "teacher_fusions":a.rewrites, "candidate_fusions":b.rewrites,
        "teacher_reservations":a.reservations, "candidate_reservations":b.reservations,
    });
    if dependent && !success {
        report["scope"] = json!("equal behavior on all well-typed inputs with matching effects and allocation outcomes after same-index producer and consumer fusion");
    }
    if elide {
        report["teacher_elided_reservations"] = json!(a.reservations);
        report["candidate_elided_reservations"] = json!(b.reservations);
        report["allocation"] = json!("all");
        report["scope"]=json!("equal behavior for all well-typed inputs and allocation outcomes, including failures, after removing proven nonallocating reservations");
    }
    if success {
        report["allocation"] = json!("successful");
        report["observations"] = json!("return-values");
    }
    Some(report)
}

fn loops(p: &Program, teacher: FnId, target: FnId, require_rewrite: bool) -> Option<Json> {
    let a = crate::loop_model(p, teacher)?;
    let b = crate::loop_model(p, target)?;
    if a.loop_count == 0
        || b.loop_count == 0
        || (require_rewrite && a.rewrites.is_empty() && b.rewrites.is_empty())
    {
        return None;
    }
    let stats = control::align(a.control, b.control)?;
    Some(json!({
        "method":"core-loop-v1","status":"proved","domain":"all",
        "scope":"equal guarded loop steps for all iteration counts and all well-typed inputs with matching effects and allocation outcomes",
        "functions":stats.functions,"regions":stats.regions,"symbolic_regions":stats.symbolic_regions,
        "decision_nodes":stats.decision_nodes,"skeleton_bytes":stats.skeleton_bytes,
        "teacher_branches":stats.teacher_branches,"candidate_branches":stats.candidate_branches,
        "return_guards":stats.return_guards,
        "teacher_unrolls":a.rewrites.iter().map(|r|r.unrolls).sum::<usize>(),
        "teacher_peels":a.rewrites.iter().map(|r|r.peels).sum::<usize>(),
        "candidate_unrolls":b.rewrites.iter().map(|r|r.unrolls).sum::<usize>(),
        "candidate_peels":b.rewrites.iter().map(|r|r.peels).sum::<usize>(),
        "teacher_loops":a.rewrites,"candidate_loops":b.rewrites,
    }))
}
