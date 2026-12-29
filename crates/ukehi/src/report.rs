//! Human and machine reports over the obligation list: `explain`, the AI-protocol request of
//! ch. 04 §8 and the provisional `makoto.proof_report.v0` of ch. 07 §4.1.
//!
//! Wording follows ch. 00 §3: Ukehi's goals are *generated*; whether one is proved is decided
//! by Saniwa and supplied by the caller.

use crate::emit::{goal_block, GoalName, LeanBundle};
use crate::model::*;
use crate::term::{term_text, Term};
use crate::CLOSED_TEST_RULE_VERSION;
use makoto_base::{Digest, SourceMap, Span};
use makoto_core::Program;
use serde_json::{json, Value};
use std::collections::HashMap;

/// Only profiled assertions have a different statement from the original
/// Lean definition. All other rows retain their modular statement and digest.
fn modular_alternative(bundle: &LeanBundle, index: usize) -> Option<&GoalName> {
    if !bundle.closed_test_rules {
        return None;
    }
    let goal = bundle.goal_names.get(index)?;
    bundle.names.goals.get(index).filter(|old| old.id == goal.id && old.statement != goal.statement)
}

/// A source location as `path:line:col`, `path@byte` without a source map, or `null`.
pub fn location(p: &Program, sources: Option<&SourceMap>, span: Span) -> Option<String> {
    if span.is_dummy() {
        return None;
    }
    match sources {
        Some(sm) if sm.file(span.file).is_some() => Some(sm.location(span)),
        _ => p.files.get(span.file.0 as usize).map(|f| format!("{f}@{}", span.lo)),
    }
}

/// A readable account of one obligation: its claim in source terms, the facts in scope with
/// where each came from, and the Lean statement. `None` if the id is unknown.
pub fn explain(p: &Program, obs: &Obligations, bundle: &LeanBundle, id: &str, sources: Option<&SourceMap>) -> Option<String> {
    let (n, o) = obs.get(id)?;
    let g = bundle.goal_names.get(n - 1)?;
    let mut out = String::new();
    out.push_str(&format!("obligation {} ({}, {})\n", o.id, o.class.as_str(), o.class.family().as_str()));
    out.push_str(&format!("  item: {}", o.item));
    if let Some(s) = o.site {
        out.push_str(&format!(", statement s{}", s.0));
    }
    out.push('\n');
    if let Some(loc) = location(p, sources, o.span) {
        out.push_str(&format!("  at: {loc}\n"));
    }
    out.push_str(&format!("  claim: {}\n", o.description));
    if !o.depends_on.is_empty() {
        out.push_str(&format!("  conditional on the assumption ledger: {}\n", o.depends_on.join(", ")));
    }
    if !g.binders.is_empty() {
        out.push_str("  variables:\n");
        for (name, ty, src) in &g.binders {
            out.push_str(&format!("    {name} : {ty} — {src}\n"));
        }
    }
    if !g.hypotheses.is_empty() {
        out.push_str("  facts in scope:\n");
        for (name, origin) in &g.hypotheses {
            out.push_str(&format!("    {name}: {origin}\n"));
        }
    }
    let lean = if let Some(original) = modular_alternative(bundle, n - 1) {
        out.push_str(&format!("  closed-test goal under Ukehi rules {CLOSED_TEST_RULE_VERSION} (digest {})\n", g.digest));
        out.push_str("    Prove the modular statement below or reduce the complete test to a normal return\n");
        out.push_str("    with this assertion true at every visit, including any repeated loop visits.\n");
        out.push_str(&format!("  modular goal {} (digest {})\n", original.lean_name, original.digest));
        original
    } else {
        out.push_str(&format!("  generated goal {} (digest {}):\n", g.lean_name, g.digest));
        g
    };
    for line in goal_block(lean).lines() {
        out.push_str("    ");
        out.push_str(line);
        out.push('\n');
    }
    Some(out)
}

/// The source text of a span with the obligation's span marked by `⟦` and `⟧`.
fn marked_source(sm: &SourceMap, item: Span, mark: Span) -> Option<String> {
    let f = sm.file(item.file)?;
    let text = f.text.get(item.lo as usize..item.hi as usize)?;
    if mark.file == item.file && item.lo <= mark.lo && mark.hi <= item.hi && mark.lo <= mark.hi {
        let a = (mark.lo - item.lo) as usize;
        let b = (mark.hi - item.lo) as usize;
        if text.is_char_boundary(a) && text.is_char_boundary(b) {
            return Some(format!("{}⟦{}⟧{}", &text[..a], &text[a..b], &text[b..]));
        }
    }
    Some(text.to_string())
}

fn item_span(p: &Program, o: &Obligation) -> Span {
    let name = |q: &makoto_core::QName| q.to_string() == o.item;
    let found = match o.item_kind {
        ItemKind::Function => p.fns.iter().find(|f| name(&f.name)).map(|f| f.span),
        ItemKind::Lemma | ItemKind::Axiom => p.lemmas.iter().find(|l| name(&l.name)).map(|l| l.span),
        ItemKind::SpecFn => p.spec_fns.iter().find(|s| name(&s.name)).map(|s| s.span),
        ItemKind::RefinementType => p.types.iter().find(|t| name(t.name())).map(|t| match t {
            makoto_core::TypeDef::Refine(r) => r.span,
            makoto_core::TypeDef::Struct(s) => s.span,
            makoto_core::TypeDef::Enum(e) => e.span,
        }),
        ItemKind::Example => p.examples.iter().find(|e| name(&e.name)).map(|e| e.span),
    };
    found.unwrap_or(Span::DUMMY)
}

/// Spec functions mentioned in a term.
fn spec_fns_in(t: &Term, out: &mut Vec<(String, String)>) {
    let mut go = |x: &Term| spec_fns_in(x, out);
    match t {
        Term::SpecFn { module, name } => {
            let k = (module.clone(), name.clone());
            if !out.contains(&k) {
                out.push(k);
            }
        }
        Term::App(h, args) => {
            go(h);
            args.iter().for_each(go);
        }
        Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => {
            go(a);
            go(b);
        }
        Term::Not(a) | Term::Neg(a) | Term::BNot(a) | Term::Proj(a, _) => go(a),
        Term::Forall(_, _, b) | Term::Exists(_, _, b) => go(b),
        Term::Let(_, _, v, b) => {
            go(v);
            go(b);
        }
        Term::Ite(c, a, b) | Term::Dite(_, c, a, b) | Term::CIte(_, c, a, b) | Term::CDite(_, _, c, a, b) => {
            go(c);
            go(a);
            go(b);
        }
        Term::Match(s, arms) => {
            go(s);
            arms.iter().for_each(|(_, b)| go(b));
        }
        Term::StructLit(_, fs) => fs.iter().for_each(|(_, v)| go(v)),
        Term::ListLit(_, xs) => xs.iter().for_each(go),
        _ => {}
    }
}

/// The Lean definition block of a spec function, cut from `Defs.lean`.
fn defs_block(defs: &str, module: &str, name: &str) -> Option<String> {
    let head = format!("def m_{module}.sf_{name} ");
    let head0 = format!("def m_{module}.sf_{name} :");
    let start = defs.find(&head).or_else(|| defs.find(&head0))?;
    let rest = &defs[start..];
    let end = rest.find("\n\n").map(|e| e + 1).unwrap_or(rest.len());
    Some(rest[..end].to_string())
}

/// The request of the AI protocol (ch. 04 §8) for one open obligation: the obligation record,
/// the goal with named hypotheses, the enclosing item's source with the span marked, the spec
/// functions the goal mentions, and the caller's residue and attempt history. `None` if the
/// id is unknown.
pub fn ai_request(
    p: &Program,
    obs: &Obligations,
    bundle: &LeanBundle,
    id: &str,
    sources: Option<&SourceMap>,
    residue: Option<&str>,
    history: &[Value],
) -> Option<Value> {
    let (n, o) = obs.get(id)?;
    let g = bundle.goal_names.get(n - 1)?;
    let mut fns = Vec::new();
    for h in &o.goal.hyps {
        spec_fns_in(&h.term, &mut fns);
    }
    spec_fns_in(&o.goal.claim, &mut fns);
    let spec_fns: Vec<Value> = fns
        .iter()
        .map(|(m, f)| {
            let printed = crate::names::spec_spelling(f);
            json!({
                "lean": format!("MakotoPkg.m_{m}.sf_{printed}"),
                "source": format!("{m}::{f}"),
                "definition": defs_block(&bundle.defs, m, &printed),
            })
        })
        .collect();
    let item_span = item_span(p, o);
    let source = sources.and_then(|sm| marked_source(sm, item_span, o.span));
    let mut request = json!({
        "protocol": "makoto.ai_request.v0",
        "obligation": {
            "id": o.id,
            "class": o.class.as_str(),
            "family": o.class.family().as_str(),
            "item": o.item,
            "site": o.site.map(|s| s.0 as u64),
            "location": location(p, sources, o.span),
            "claim": o.description,
            "goal_digest": g.digest.to_string(),
            "depends_on": o.depends_on,
        },
        "goal": {
            "lean_name": g.lean_name,
            "statement": g.statement,
            "variables": g.binders.iter().map(|(n, t, s)| json!({ "name": n, "type": t, "stands_for": s })).collect::<Vec<_>>(),
            "hypotheses": g.hypotheses.iter().map(|(n, s)| json!({ "name": n, "origin": s })).collect::<Vec<_>>(),
        },
        "source": {
            "item": o.item,
            "location": location(p, sources, item_span),
            "text": source,
        },
        "spec_functions": spec_fns,
        "residue": residue,
        "history": history,
        "rules": {
            "ukehi_rules": obs.rules.number(),
            "assume_or_axiom_allowed": false,
        },
    });
    if let Some(original) = modular_alternative(bundle, n - 1) {
        request["rules"]["ukehi_rules"] = json!(CLOSED_TEST_RULE_VERSION);
        request["goal"]["lean_name"] = Value::Null;
        request["goal"]["modular"] = json!({
            "lean_name": original.lean_name,
            "statement": original.statement,
            "goal_digest": original.digest,
            "ukehi_rules": bundle.rules.number(),
        });
    }
    Some(request)
}

/// Why an obligation is open (ch. 04 §1.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenReason {
    NoEvidence,
    Rejected,
    Inconclusive,
}

impl OpenReason {
    pub fn as_str(self) -> &'static str {
        match self {
            OpenReason::NoEvidence => "no_evidence",
            OpenReason::Rejected => "rejected",
            OpenReason::Inconclusive => "inconclusive",
        }
    }
}

/// What the caller learned about one obligation. Whether accepted evidence makes the
/// obligation `proved` or `assumed` follows from its `depends_on` (ch. 04 §1.2).
#[derive(Clone, Debug, PartialEq)]
pub enum Verdict {
    /// Saniwa accepted this evidence, using exactly these axioms.
    Accepted { evidence: Digest, axioms: Vec<String> },
    Open(OpenReason),
    /// A counterexample confirmed against the canonical goal (ch. 04 §8 rule 4).
    Refuted,
}

/// The provisional `makoto.proof_report.v0` (ch. 07 §4.1). Obligations without a verdict are
/// `open` with reason `no_evidence`.
pub fn proof_report(p: &Program, obs: &Obligations, bundle: &LeanBundle, verdicts: &[(String, Verdict)], sources: Option<&SourceMap>) -> Value {
    // Preserve the first verdict for each id. Only the obligation list orders the report.
    let mut by_id = HashMap::with_capacity(verdicts.len());
    for (id, verdict) in verdicts {
        by_id.entry(id.as_str()).or_insert(verdict);
    }
    let mut totals = [0u64; 4]; // proved, assumed, open, refuted
    let mut units: Vec<(&str, ItemKind, [u64; 4])> = Vec::new();
    let mut rows = Vec::with_capacity(obs.list.len());
    let no_axioms: &[String] = &[];
    for (k, o) in obs.list.iter().enumerate() {
        let (status, idx, reason, evidence, axioms) = match by_id.get(o.id.as_str()).copied() {
            Some(Verdict::Accepted { evidence, axioms }) => {
                if o.depends_on.is_empty() {
                    ("proved", 0, None, Some(evidence.to_string()), axioms.as_slice())
                } else {
                    ("assumed", 1, None, Some(evidence.to_string()), axioms.as_slice())
                }
            }
            Some(Verdict::Open(r)) => ("open", 2, Some(r.as_str()), None, no_axioms),
            None => ("open", 2, Some(OpenReason::NoEvidence.as_str()), None, no_axioms),
            Some(Verdict::Refuted) => ("refuted", 3, None, None, no_axioms),
        };
        totals[idx] += 1;
        match units.last_mut() {
            Some((u, _, c)) if *u == o.item.as_str() => c[idx] += 1,
            _ => {
                let mut c = [0u64; 4];
                c[idx] += 1;
                units.push((o.item.as_str(), o.item_kind, c));
            }
        }
        let mut row = json!({
            "id": o.id,
            "kind": o.class.as_str(),
            "family": o.class.family().as_str(),
            "status": status,
            "reason": reason,
            "title": o.description,
            "location": location(p, sources, o.span),
            "goal": bundle.goal_names.get(k).map(|g| g.digest.to_string()),
            "evidence": evidence,
            "axioms": axioms,
            "assumptions": o.depends_on,
        });
        if bundle.closed_test_rules {
            if let Some(original) = modular_alternative(bundle, k) {
                row["ukehi_rules"] = json!(CLOSED_TEST_RULE_VERSION);
                row["modular_goal_digest"] = json!(original.digest);
            } else {
                row["ukehi_rules"] = json!(bundle.rules.number());
            }
        }
        rows.push(row);
    }
    drop(by_id);
    let counts = |c: &[u64; 4]| json!({ "proved": c[0], "assumed": c[1], "open": c[2], "refuted": c[3], "total": c.iter().sum::<u64>() });
    let mut report = json!({
        "schema": "makoto.proof_report.v0",
        "provisional": true,
        "subject": { "kind": "makoto_package", "name": p.package },
        "checkers": [{
            "name": "ukehi",
            "role": "generated goals",
            "rules": if bundle.closed_test_rules { CLOSED_TEST_RULE_VERSION } else { bundle.rules.number() },
            "prelude": bundle.prelude_digest.to_string(),
            "definitions": bundle.definitions_digest.to_string(),
        }],
    });
    report["totals"] = counts(&totals);
    report["units"] = units.into_iter().map(|(u, kind, c)| {
        let mut v = counts(&c);
        v["unit"] = json!(u);
        v["kind"] = serde_json::to_value(kind).unwrap_or(Value::Null);
        v
    }).collect();
    report["obligations"] = Value::Array(rows);
    report["assumptions"] = obs.ledger.iter().map(|e| json!({
        "kind": e.kind.as_str(),
        "id": e.id,
        "location": location(p, sources, e.span),
        "statement": e.statement,
    })).collect();
    report
}

/// The claim of an obligation printed on its own when it is closed (for tests and tools);
/// claims mentioning goal variables cannot be printed outside their goal.
pub fn closed_claim_text(o: &Obligation) -> Option<String> {
    term_text(&o.goal.claim).ok()
}

#[cfg(test)]
mod tests;
