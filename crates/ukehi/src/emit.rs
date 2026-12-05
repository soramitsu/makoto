//! `MakotoPkg/Goals.lean`, the name map, and the digests of appendix A1 §9.

use crate::defs::{self, GOALS_FOOTER, GOALS_PROLOGUE};
use crate::model::*;
use crate::names::{self, U_PRINT};
use crate::term::{carrier_text, goal_statement, Bv, Term};
use makoto_base::{digest, to_canonical, Diagnostic, Digest, DigestKind};
use makoto_core::*;
use serde_json::{json, Value};

/// The Ukehi rule version (ch. 04 §1): the obligation rules and the printer of appendix A1.
pub const RULE_VERSION: u32 = 1;

/// The trusted logic prelude this toolchain ships (`formal/lean/Makoto/Prelude.lean`).
pub const PRELUDE_LEAN: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/lean/Makoto/Prelude.lean"));

/// The fixed frontend options under which the generated modules are elaborated (A1 §1, as
/// amended): set by the driver, never written in the generated text.
pub const LEAN_OPTIONS: [&str; 3] = ["-DautoImplicit=false", "-Dlinter.unusedVariables=false", "-DmaxRecDepth=4096"];

/// `digest(prelude, bytes)` (A1 §9).
pub fn prelude_digest_of(bytes: &[u8]) -> Digest {
    digest(DigestKind::Prelude, bytes)
}

/// The digest of the prelude this toolchain ships.
pub fn prelude_digest() -> Digest {
    prelude_digest_of(PRELUDE_LEAN.as_bytes())
}

/// `digest(definitions, bytes of MakotoPkg/Defs.lean)` (A1 §9).
pub fn definitions_digest(defs: &str) -> Digest {
    digest(DigestKind::Definitions, defs.as_bytes())
}

/// The goal digest (A1 §9): over the rule version, the prelude and definitions digests, and
/// the goal's canonical statement.
pub fn goal_digest(prelude: &Digest, definitions: &Digest, statement: &str) -> Digest {
    let v = json!({
        "rules": RULE_VERSION,
        "prelude": prelude.to_string(),
        "definitions": definitions.to_string(),
        "statement": statement,
    });
    let text = to_canonical(&v).expect("a goal-digest record is canonical JSON");
    digest(DigestKind::Goal, text.as_bytes())
}

/// The base digest (A1 §9): over the kernel build, the tool-owned support modules (name and
/// `digest(source, bytes)`, in import order), the prelude and definitions digests and the
/// complete ordered list of `[id, goal digest]` pairs.
pub fn base_digest(kernel: &Digest, support: &[(String, Digest)], prelude: &Digest, definitions: &Digest, goals: &[(String, Digest)]) -> Digest {
    let v = json!({
        "kernel": kernel.to_string(),
        "support": support.iter().map(|(n, d)| json!([n, d.to_string()])).collect::<Vec<_>>(),
        "prelude": prelude.to_string(),
        "definitions": definitions.to_string(),
        "goals": goals.iter().map(|(i, d)| json!([i, d.to_string()])).collect::<Vec<_>>(),
    });
    let text = to_canonical(&v).expect("a base-digest record is canonical JSON");
    digest(DigestKind::Base, text.as_bytes())
}

/// `digest(source, bytes)` of a support module (A1 §9).
pub fn support_digest(bytes: &[u8]) -> Digest {
    digest(DigestKind::Source, bytes)
}

/// One generated goal.
#[derive(Clone, Debug, PartialEq)]
pub struct GoalName {
    /// 1-based position in the goal list.
    pub number: usize,
    /// `MakotoPkg.Goals.G<n>`
    pub lean_name: String,
    pub id: String,
    /// The canonical statement (A1 §8.1): no final line break.
    pub statement: String,
    pub digest: Digest,
    /// The printed names of the goal's universally quantified variables, with what each
    /// stands for in source terms, in order.
    pub binders: Vec<(String, String, String)>,
    /// The printed hypothesis names with their origins.
    pub hypotheses: Vec<(String, String)>,
}

/// Generated name ↔ source name (A1 §2), for diagnostics and proof authors.
#[derive(Clone, Debug, PartialEq)]
pub struct NameMap {
    /// `(Lean name, source name)` of every struct, enum, field, variant and spec function.
    pub globals: Vec<(String, String)>,
    pub goals: Vec<GoalName>,
}

impl NameMap {
    /// The name map as JSON (keys in canonical order when serialized canonically).
    pub fn to_json(&self) -> Value {
        json!({
            "globals": self.globals.iter().map(|(l, s)| json!({ "lean": l, "source": s })).collect::<Vec<_>>(),
            "goals": self.goals.iter().map(|g| json!({
                "number": g.number as u64,
                "lean": g.lean_name,
                "id": g.id,
                "binders": g.binders.iter().map(|(n, c, s)| json!({ "name": n, "type": c, "stands_for": s })).collect::<Vec<_>>(),
                "hypotheses": g.hypotheses.iter().map(|(n, o)| json!({ "name": n, "origin": o })).collect::<Vec<_>>(),
            })).collect::<Vec<_>>(),
        })
    }
}

/// The generated Lean text of a program and its digests.
#[derive(Clone, Debug, PartialEq)]
pub struct LeanBundle {
    /// `MakotoPkg/Defs.lean`
    pub defs: String,
    /// `MakotoPkg/Goals.lean`
    pub goals: String,
    pub names: NameMap,
    /// One entry per obligation, in goal-list order.
    pub goal_names: Vec<GoalName>,
    pub prelude_digest: Digest,
    pub definitions_digest: Digest,
}

impl LeanBundle {
    /// `[id, goal digest]` in goal-list order (the `goals` member of the base digest).
    pub fn goal_digests(&self) -> Vec<(String, Digest)> {
        self.goal_names.iter().map(|g| (g.id.clone(), g.digest)).collect()
    }

    pub fn goal(&self, id: &str) -> Option<&GoalName> {
        self.goal_names.iter().find(|g| g.id == id)
    }
}

/// Generate `Defs` and `Goals` for a program and its obligation list, with the prelude this
/// toolchain ships.
pub fn emit(p: &Program, obs: &Obligations) -> Result<LeanBundle, Vec<Diagnostic>> {
    emit_with_prelude(p, obs, &prelude_digest())
}

/// As [`emit`], with an explicit prelude digest.
pub fn emit_with_prelude(p: &Program, obs: &Obligations, prelude: &Digest) -> Result<LeanBundle, Vec<Diagnostic>> {
    let defs = defs::defs_text(p).map_err(|d| vec![d])?;
    let definitions = definitions_digest(&defs);
    let mut blocks = Vec::new();
    let mut goal_names = Vec::new();
    for (i, o) in obs.list.iter().enumerate() {
        let n = i + 1;
        let g = &o.goal;
        let binders: Vec<(Bv, crate::term::Carrier)> = g.binders.iter().map(|b| (b.bv.clone(), b.carrier.clone())).collect();
        let hyps: Vec<Term> = g.hyps.iter().map(|h| h.term.clone()).collect();
        let (statement, names) = goal_statement(&binders, &hyps, &g.claim).map_err(|e| {
            vec![Diagnostic::error(U_PRINT, o.span, format!("goal `{}` could not be printed: {}", o.id, e.0))]
        })?;
        let mut block = format!("def G{n} : Prop :=\n");
        for line in statement.split('\n') {
            block.push_str("  ");
            block.push_str(line);
            block.push('\n');
        }
        blocks.push(block);
        goal_names.push(GoalName {
            number: n,
            lean_name: format!("MakotoPkg.Goals.G{n}"),
            id: o.id.clone(),
            digest: goal_digest(prelude, &definitions, &statement),
            statement,
            binders: names
                .into_iter()
                .zip(&g.binders)
                .map(|(name, b)| (name, carrier_text(&b.carrier), b.source.clone()))
                .collect(),
            hypotheses: g.hyps.iter().enumerate().map(|(k, h)| (format!("h{}", k + 1), h.origin.clone())).collect(),
        });
    }
    let goals = defs::module(GOALS_PROLOGUE, &blocks, GOALS_FOOTER);
    Ok(LeanBundle {
        defs,
        goals,
        names: NameMap { globals: globals(p), goals: goal_names.clone() },
        goal_names,
        prelude_digest: *prelude,
        definitions_digest: definitions,
    })
}

fn globals(p: &Program) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let ok = |s: &str| names::is_ident(s);
    for t in &p.types {
        match t {
            TypeDef::Struct(s) if ok(&s.name.module) && ok(&s.name.name) => {
                let base = format!("MakotoPkg.m_{}.T_{}", s.name.module, s.name.name);
                out.push((base.clone(), s.name.to_string()));
                for f in s.fields.iter().filter(|f| ok(&f.name)) {
                    out.push((format!("{base}.f_{}", f.name), format!("{}.{}", s.name, f.name)));
                }
            }
            TypeDef::Enum(e) if ok(&e.name.module) && ok(&e.name.name) => {
                let base = format!("MakotoPkg.m_{}.T_{}", e.name.module, e.name.name);
                out.push((base.clone(), e.name.to_string()));
                for v in e.variants.iter().filter(|v| ok(v)) {
                    out.push((format!("{base}.v_{v}"), format!("{}::{v}", e.name)));
                }
            }
            _ => {}
        }
    }
    for sf in &p.spec_fns {
        if ok(&sf.name.module) && ok(&sf.name.name) {
            out.push((format!("MakotoPkg.m_{}.sf_{}", sf.name.module, sf.name.name), sf.name.to_string()));
        }
    }
    out
}

/// The text of one goal as it appears in `Goals.lean` (for reports).
pub fn goal_block(g: &GoalName) -> String {
    let mut block = format!("def G{} : Prop :=\n", g.number);
    for line in g.statement.split('\n') {
        block.push_str("  ");
        block.push_str(line);
        block.push('\n');
    }
    block
}
