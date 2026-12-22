//! Directional comparisons of two entries in one validated, obligation-checked
//! Core program. A successful claim is relative to the supplied relation.
//! The caller is responsible for validating Core and its source obligations.
//! Unspecified state is always compared exactly. Resource guarantees depend
//! on the supplied target costs. No wall-clock assertion follows from steps.

use crate::{closed_test::pure_functions, equivalence, FnId, ParamMode, Program, Ty};
use makoto_base::{digest, to_canonical, DigestKind};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value as Json};
use std::collections::{BTreeMap, BTreeSet};

/// A smaller count is preferable. Counts exclude predicate evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Metric {
    /// Executed entry statements, including calls, tests and returns.
    Steps,
    /// Executed conditionals, switches and loop guard decisions.
    Branches,
    /// Executed assignments. Initializing a local is a separate Core operation.
    Writes,
    Nanoseconds,
    #[serde(rename = "memory_bytes")]
    MemoryBytes,
    Allocations,
    #[serde(rename = "io_bytes")]
    IoBytes,
}

/// Predicate arguments are (original result, candidate result), optionally
/// preceded by the shared entry inputs in signature order. All are read-only.
/// A predicate states "candidate is at least as good as original".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode<'a> {
    /// Require the relation on every input.
    Behavioral(FnId),
    /// Compare state with a user relation while preserving the complete result.
    BehavioralState,
    StrictState,
    /// Also exhibit an input where the reverse relation fails.
    Strict(FnId),
    /// Keep the complete result and never increase the specified count.
    Cost(Metric),
    /// Meet the deadline on every input, with result equality unless a relation is given.
    Timed {
        deadline: u64,
        predicate: Option<FnId>,
    },
    /// Require every objective weakly and a strict gain somewhere. Without
    /// predicates the complete result must also be equal.
    Pareto {
        predicates: &'a [FnId],
        metrics: &'a [Metric],
    },
}

/// Additional charges for a target. Memory counts cumulative bytes, not peak RSS.
#[derive(Default, Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Resources {
    pub nanoseconds: u64,
    pub memory_bytes: u64,
    pub allocations: u64,
    pub io_bytes: u64,
}

#[derive(Default, Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Limits {
    pub nanoseconds: Option<u64>,
    pub memory_bytes: Option<u64>,
    pub allocations: Option<u64>,
    pub io_bytes: Option<u64>,
}

/// Charge the base cost on every executable statement plus the complete
/// additional cost for each call, whether summarized or synchronized.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ResourceModel {
    pub target: String,
    pub statement: Resources,
    pub calls: BTreeMap<String, Resources>,
    #[serde(default)]
    pub limits: Limits,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Laws {
    #[default]
    None,
    Preorder,
    PartialOrder,
    TotalPreorder,
    TotalOrder,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum DeadlineGoal {
    #[default]
    Meet,
    Improve,
}

#[derive(Clone, Default)]
pub struct Options {
    /// Zero-based mutable parameter index and its comparison predicate.
    pub states: Vec<(usize, FnId)>,
    pub laws: Laws,
    pub deadline: Option<u64>,
    pub deadline_goal: DeadlineGoal,
    pub resources: Option<ResourceModel>,
    pub use_contracts: bool,
    /// Intermediate functions in directed order.
    pub via: Vec<FnId>,
    /// Independently reviewed policy, excluding the candidate implementation.
    pub expected_policy: Option<String>,
}

pub(crate) struct Predicate {
    pub id: FnId,
    pub with_inputs: bool,
}

pub(crate) struct Plan {
    pub predicates: Vec<Predicate>,
    pub metrics: Vec<Metric>,
    pub deadline: Option<u64>,
    pub strict: bool,
    pub states: Vec<(usize, Predicate)>,
    pub deadline_goal: DeadlineGoal,
    pub resources: Option<ResourceModel>,
    pub use_contracts: bool,
}

fn checked_predicate(
    p: &Program,
    entry: FnId,
    id: FnId,
    opaque: &BTreeSet<FnId>,
    ty: &Ty,
) -> Result<Predicate, String> {
    let f = p
        .fns
        .get(id.index())
        .ok_or("unknown refinement predicate")?;
    let inputs = p.func(entry);
    let with_inputs = f.params.len() == inputs.params.len() + 2;
    let signature = f
        .params
        .iter()
        .all(|a| matches!(a.mode, ParamMode::Value | ParamMode::Ref))
        && f.ret == Ty::Bool
        && f.requires.is_empty()
        && (with_inputs || f.params.len() == 2)
        && f.params.iter().enumerate().all(|(i, a)| {
            let expected = if with_inputs && i < inputs.params.len() {
                &inputs.locals[inputs.params[i].local.index()].ty
            } else {
                ty
            };
            &f.locals[a.local.index()].ty == expected
        });
    if !signature {
        return Err(format!("{} must accept read-only (original, candidate) results, optionally preceded by the shared inputs, and return bool without preconditions", f.name));
    }
    let functions = pure_functions(p, id).ok_or("refinement predicates must be pure and total")?;
    if !opaque.is_disjoint(&functions) {
        return Err(
            "a predicate cannot call the compared entries or their opaque dependencies".into(),
        );
    }
    Ok(Predicate { id, with_inputs })
}

/// Prove a pointwise comparison for every well-typed input. The predicate is
/// interpreted in Core on the actual pair of outcomes. Failure to prove includes
/// unsupported operations, resource exhaustion, and missing strict witnesses.
pub fn prove(p: &Program, original: FnId, candidate: FnId, mode: Mode<'_>) -> Result<Json, String> {
    prove_with(p, original, candidate, mode, &Options::default())
}

/// Every link uses exactly the same policy and the same shared initial inputs.
/// Transitivity is checked over arbitrary outcomes, including unreachable ones.
pub fn prove_with(
    p: &Program,
    original: FnId,
    candidate: FnId,
    mode: Mode<'_>,
    options: &Options,
) -> Result<Json, String> {
    let mut chain = vec![original];
    chain.extend_from_slice(&options.via);
    chain.push(candidate);
    let mut opaque = BTreeSet::new();
    let mut seen = BTreeSet::new();
    for &id in &chain {
        if !seen.insert(id) {
            return Err("refinement needs distinct entries".into());
        }
        equivalence::matching_signature(p, original, id)?;
        opaque
            .extend(pure_functions(p, id).ok_or("refinement requires pure, total entry closures")?);
    }
    let entry = p.func(original);
    let (name, predicates, metrics, scope) = match mode {
        Mode::Behavioral(id) => ("behavioral", vec![id], vec![], "the specified outcome relation on every input"),
        Mode::Strict(id) => ("strict", vec![id], vec![], "the specified relation on every input and a strict improvement on at least one input"),
        Mode::BehavioralState | Mode::StrictState => {
            if options.states.is_empty(){return Err("a state comparison needs a mutable predicate".into());}
            if mode==Mode::StrictState {
                ("strict",vec![],vec![],"equal results with a strict state improvement on at least one input")
            } else {
                ("behavioral",vec![],vec![],"equal results on every input")
            }
        }
        Mode::Cost(metric) => ("cost", vec![], vec![metric], "equal results with no increase in the selected cost on any input"),
        Mode::Timed { predicate,.. } => ("timed", predicate.into_iter().collect(), vec![], "candidate completion within the Core step deadline and the required outcome relation on every input"),
        Mode::Pareto { predicates, metrics } => {
            if predicates.len() + metrics.len() + options.states.len() < 2 {
                return Err("Pareto refinement needs at least two distinct objectives".into());
            }
            ("pareto", predicates.to_vec(), metrics.to_vec(),
                "no regression on any objective and a strict improvement on at least one input")
        }
    };
    let deadline = match mode {
        Mode::Timed { deadline, .. } if options.deadline.is_none() => Some(deadline),
        Mode::Timed { .. } => return Err("duplicate deadline".into()),
        _ => options.deadline,
    };
    if deadline == Some(0) || (options.deadline_goal == DeadlineGoal::Improve && deadline.is_none())
    {
        return Err("the deadline must be positive".into());
    }
    if predicates.iter().collect::<BTreeSet<_>>().len() != predicates.len()
        || metrics.iter().collect::<BTreeSet<_>>().len() != metrics.len()
        || options
            .states
            .iter()
            .map(|x| x.0)
            .collect::<BTreeSet<_>>()
            .len()
            != options.states.len()
    {
        return Err("duplicate refinement objective".into());
    }
    let resource_metric = metrics
        .iter()
        .any(|m| !matches!(m, Metric::Steps | Metric::Writes | Metric::Branches));
    match &options.resources {
        Some(m) if m.target.trim().is_empty() || m.statement.nanoseconds==0 || (!resource_metric && m.limits==Limits::default()) => {
            return Err("resource model needs a target, positive statement time and a resource metric or limit".into())
        }
        None if resource_metric=>return Err("resource metrics require a target resource model".into()),
        _=>()
    }
    let states = options
        .states
        .iter()
        .map(|&(i, id)| {
            let param = entry
                .params
                .get(i)
                .filter(|a| a.mode == ParamMode::RefMut)
                .ok_or_else(|| format!("parameter {i} is not mutable"))?;
            Ok((
                i,
                checked_predicate(
                    p,
                    original,
                    id,
                    &opaque,
                    &entry.locals[param.local.index()].ty,
                )?,
            ))
        })
        .collect::<Result<_, String>>()?;
    let plan = Plan {
        predicates: predicates
            .iter()
            .map(|&id| checked_predicate(p, original, id, &opaque, &entry.ret))
            .collect::<Result<_, _>>()?,
        states,
        metrics,
        deadline,
        deadline_goal: options.deadline_goal,
        strict: matches!(
            mode,
            Mode::Strict(_) | Mode::StrictState | Mode::Pareto { .. }
        ),
        resources: options.resources.clone(),
        use_contracts: options.use_contracts,
    };
    let has_predicates = !plan.predicates.is_empty() || !plan.states.is_empty();
    let laws = if options.laws == Laws::None && chain.len() > 2 && has_predicates {
        Laws::Preorder
    } else {
        options.laws
    };
    if laws != Laws::None && !has_predicates {
        return Err("order laws require a predicate".into());
    }
    let law_evidence = equivalence::check_laws(p, original, &plan, laws)?;
    let model = |id| crate::contract_model_digest(p, id).ok_or("missing rooted Core model");
    let names = predicates
        .iter()
        .map(|&id| p.func(id).name.to_string())
        .collect::<Vec<_>>();
    let digests = predicates
        .iter()
        .copied()
        .map(model)
        .collect::<Result<Vec<_>, _>>()?;
    let states = options
        .states
        .iter()
        .map(|&(i, id)| {
            Ok(json!({"parameter":i,"predicate":p.func(id).name.to_string(),"digest":model(id)?}))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let via = options
        .via
        .iter()
        .map(|&id| Ok(json!({"entry":p.func(id).name.to_string(),"digest":model(id)?})))
        .collect::<Result<Vec<_>, String>>()?;
    let mut edges = vec![];
    let mut contracts = BTreeMap::new();
    for pair in chain.windows(2) {
        let mut edge = equivalence::prove_relation(p, pair[0], pair[1], &plan)?;
        if let Some(items) = edge["contract_digests"].as_object() {
            for (name, hash) in items {
                contracts.insert(name.clone(), hash.clone());
            }
        }
        edge["from"] = json!(p.func(pair[0]).name.to_string());
        edge["to"] = json!(p.func(pair[1]).name.to_string());
        edges.push(edge);
    }
    // Preorders are transitive at fixed inputs. A strict improvement on one
    // link survives every other weak link. Only the original can miss a
    // deadline since every new implementation is required to meet it.
    for (required, key) in [
        (plan.strict, "strict_witness"),
        (
            plan.deadline_goal == DeadlineGoal::Improve,
            "deadline_witness",
        ),
    ] {
        if required && !edges.iter().any(|e| e.get(key).is_some()) {
            return Err(format!(
                "{key} unproved: no input was certified to improve independently of opaque replies"
            ));
        }
    }
    let mut proof = if edges.len() == 1 {
        edges.pop().unwrap()
    } else {
        let mut composed = json!({});
        for key in ["strict_witness", "deadline_witness"] {
            if let Some(edge) = edges.iter().find(|e| e.get(key).is_some()) {
                composed[key] = edge[key].clone();
            }
        }
        composed["composition"] = Json::Array(edges);
        composed
    };
    let mutable = entry
        .params
        .iter()
        .enumerate()
        .filter_map(|(i, a)| (a.mode == ParamMode::RefMut).then_some(i))
        .collect::<Vec<_>>();
    let method = format!("core-{name}-refinement-v2");
    let policy = json!({
        "method":method,"original":entry.name.to_string(),"original_digest":model(original)?,
        "candidate":p.func(candidate).name.to_string(),"via":via,
        "predicates":names,"predicate_digests":digests,"state_predicates":states,
        "metrics":plan.metrics,"deadline":deadline,"deadline_policy":plan.deadline_goal,
        "resources":plan.resources,"use_contracts":plan.use_contracts,"contract_digests":contracts,"laws":laws
    });
    let hash = digest(
        DigestKind::Core,
        to_canonical(&policy).map_err(|e| e.to_string())?.as_bytes(),
    )
    .to_hex();
    if let Some(pin) = &options.expected_policy {
        if pin.strip_prefix("sha256:").unwrap_or(pin) != hash {
            return Err("refinement policy digest differs from the trusted policy".into());
        }
    }
    let state_scope = if states.is_empty() {
        "preserving all mutable post-states"
    } else {
        "checking the specified mutable predicates and preserving every other mutable post-state"
    };
    proof
        .as_object_mut()
        .unwrap()
        .extend(policy.as_object().unwrap().clone());
    proof["policy_digest"] = json!(hash);
    proof["law_evidence"] = law_evidence;
    proof["status"] = json!("proved");
    proof["domain"] = json!("all");
    proof["mode"] = json!(name);
    proof["scope"] = json!(format!("{scope}, {state_scope}"));
    proof["mutable_parameters"] = json!(mutable);
    proof["result_comparison"] = json!(if predicates.is_empty() {
        "equal"
    } else {
        "predicates"
    });
    Ok(proof)
}
