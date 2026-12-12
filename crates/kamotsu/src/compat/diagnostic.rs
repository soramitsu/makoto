//! Reconstruct human-readable examples from replayed bindings. No printed
//! labels or snippets participate in certificate production or verification.
use super::{decision::Pair, proof, surface};
use crate::Package;
use makoto_core::{Func, LocalOrigin, QName};
use serde_json::{json, Value};
use ukehi::compat::Role;

fn function<'a>(pkg: &'a Package, name: &QName) -> Option<&'a Func> {
    pkg.program().fns.iter().find(|f| &f.name == name)
}

fn parameter(f: Option<&Func>, i: usize) -> String {
    if let Some(local) = f.and_then(|f| f.locals.get(f.params.get(i)?.local.index())) {
        if let LocalOrigin::Source { name, .. } = &local.origin {
            return name.clone();
        }
    }
    format!("argument[{i}]")
}

pub(super) fn counterexample(pair: &Pair, finding: &Value) -> Option<Value> {
    let goal = finding.get("goal")?.as_str()?;
    let tuple = finding.get("bindings")?.as_array()?;
    let ctx = proof::context(
        &pair.a,
        &surface::owners(pair.old),
        &pair.b,
        &surface::owners(pair.new),
        &pair.delta,
    )
    .ok()?;
    let entry = ctx.entries.iter().find(|e| e.id == goal)?;
    let name = QName::new(&entry.key.1, &entry.key.2);
    let f = function(&pair.a, &name);
    let values: Vec<_> = entry
        .binders
        .iter()
        .zip(tuple)
        .map(|(b, v)| {
            let (role, label) = match b.role {
                Role::Entry(i) => ("input", parameter(f, i)),
                Role::Final(i) => ("output", parameter(f, i)),
                Role::Result => ("result", "result".into()),
                Role::Base => ("base", "base".into()),
            };
            json!({"role":role,"name":label,"value":v})
        })
        .collect();
    let (_, obligation) = ctx.obligations.get(goal)?;
    let mut detail = json!({"claim":obligation.description,"values":values});
    let ordinal = |prefix| {
        obligation
            .description
            .strip_prefix(prefix)
            .and_then(|s| s.parse::<usize>().ok())
            .and_then(|i| i.checked_sub(1))
    };
    if let Some(n) = ordinal("OLD ensures ") {
        if let Some(clause) = f.and_then(|f| f.ensures.get(n)) {
            detail["old_clause"] = json!(pair.a.map.snippet(clause.span));
        }
    }
    if let Some(n) = ordinal("NEW requires ") {
        if let Some(clause) = function(&pair.b, &name).and_then(|f| f.requires.get(n)) {
            detail["new_clause"] = json!(pair.b.map.snippet(clause.span));
        }
    }
    Some(detail)
}

pub(super) fn describe(example: &Value) -> String {
    let values = example["values"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|v| {
            let key = v["name"].as_str().unwrap_or("?");
            let role = v["role"].as_str().unwrap_or("");
            let label = match role {
                "input" => format!("old({key})"),
                _ => key.to_owned(),
            };
            let value = v["value"]
                .as_str()
                .map(str::to_owned)
                .unwrap_or_else(|| v["value"].to_string());
            format!("{label} = {value}")
        })
        .collect::<Vec<_>>();
    let clause = example["old_clause"]
        .as_str()
        .or_else(|| example["new_clause"].as_str())
        .or_else(|| example["claim"].as_str())
        .unwrap_or("");
    format!(
        "replayed counterexample for {clause}\n{}",
        values.join(", ")
    )
}
