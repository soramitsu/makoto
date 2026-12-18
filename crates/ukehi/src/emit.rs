//! `MakotoPkg/Goals.lean`, the name map, and the digests of appendix A1 §9.

use crate::defs::{self, GOALS_FOOTER, GOALS_PROLOGUE};
use crate::model::*;
use crate::names::{self, U_PRINT};
use crate::term::{carrier_text, goal_statement_parts};
use makoto_base::{digest, to_canonical, Diagnostic, Digest, DigestKind};
use makoto_core::*;
use serde_json::{json, Value};

/// The Ukehi rule version of the 0.1 toolchain (ch. 04 §1): the obligation rules and the
/// printer of appendix A1. It is what [`crate::enumerate`] generates, and what the toolchain
/// identity records for a package under manifest `makoto = "0.1.0"`.
///
/// [0.2] Rules version 2 (ch. 04 §9) is [`RULE_VERSION_2`], selected with
/// [`crate::enumerate_with`]`(p, Rules::V2)`. The version a goal list was generated under is
/// [`Obligations::rules`], and goal digests record that one. Plan §1.6 names
/// `RULE_VERSION = 2`; this constant keeps the value the toolchain identity of a 0.1 package
/// records (`kamotsu/src/identity.rs`, `native_proof/mod.rs`), so that no 0.1 digest moves
/// (D-200) until the manifest-driven selection lands (lane L11).
pub const RULE_VERSION: u32 = 1;

/// [0.2] Ukehi rules version 2 (ch. 04 §9, D-193).
pub const RULE_VERSION_2: u32 = 2;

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

/// The goal digest (A1 §9) under rules version 1: over the rule version, the prelude and
/// definitions digests, and the goal's canonical statement.
pub fn goal_digest(prelude: &Digest, definitions: &Digest, statement: &str) -> Digest {
    goal_digest_with(Rules::V1, prelude, definitions, statement)
}

/// The goal digest (A1 §9) under the given rule version.
pub fn goal_digest_with(rules: Rules, prelude: &Digest, definitions: &Digest, statement: &str) -> Digest {
    digest_statement(rules.number(), prelude, definitions, statement)
}

pub(crate) fn digest_statement(rules: u32, prelude: &Digest, definitions: &Digest, statement: &str) -> Digest {
    let v = json!({
        "rules": rules,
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
    /// The name map and modular statements that correspond to `Goals.lean`.
    pub names: NameMap,
    /// One entry per obligation, in goal-list order. The native closed-test
    /// profile binds its own statements here and retains the originals in `names`.
    pub goal_names: Vec<GoalName>,
    pub prelude_digest: Digest,
    pub definitions_digest: Digest,
    /// The rule version of the obligation list the bundle was generated from.
    pub rules: Rules,
    /// The selected native profile extends the modular rules for eligible tests.
    pub closed_test_rules: bool,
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
    emit_bundle(p, obs, prelude, 1)
}

/// Generate the bundle using up to `jobs` workers for independent goal statements.
pub fn emit_with_jobs(p: &Program, obs: &Obligations, jobs: usize) -> Result<LeanBundle, Vec<Diagnostic>> {
    emit_bundle(p, obs, &prelude_digest(), jobs)
}

fn emit_bundle(p: &Program, obs: &Obligations, prelude: &Digest, jobs: usize) -> Result<LeanBundle, Vec<Diagnostic>> {
    let rules = obs.rules;
    let defs = {
        let _bounds = crate::render::SliceBounds::enter(p, rules);
        defs::defs_text(p).map_err(|d| vec![d])?
    };
    let definitions = definitions_digest(&defs);
    let render = |start: usize, chunk: &[Obligation]| -> Result<Vec<GoalName>, Vec<Diagnostic>> {
        chunk.iter().enumerate().map(|(i, o)| render_goal(rules, start + i + 1, o, prelude, &definitions)).collect()
    };
    // For small bundles thread startup costs more than printing. Limit simultaneous
    // printers as each holds the statement and its canonical digest input in memory.
    let obligations = obs.list.as_slice();
    let workers = jobs.min(4).min(obligations.len().div_ceil(128));
    let goal_names = if workers <= 1 {
        render(0, obligations)?
    } else {
        let width = obligations.len().div_ceil(workers);
        std::thread::scope(|scope| -> Result<_, Vec<Diagnostic>> {
            let (first, rest) = obligations.split_at(width);
            let pending: Vec<_> = rest.chunks(width).enumerate().map(|(i, chunk)| {
                let start = (i + 1) * width;
                // The printer recurses through nested terms.
                let handle = std::thread::Builder::new().stack_size(8 * 1024 * 1024)
                    .spawn_scoped(scope, move || render(start, chunk));
                (start, chunk, handle)
            }).collect();
            let mut names = render(0, first)?;
            // Joining in source order also preserves which diagnostic is reported first.
            for (start, chunk, handle) in pending {
                let part = match handle {
                    Ok(worker) => worker.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
                    Err(_) => render(start, chunk),
                };
                names.extend(part?);
            }
            Ok(names)
        })?
    };
    let blocks = goal_names.iter().map(goal_block).collect::<Vec<_>>();
    let goals = defs::module(GOALS_PROLOGUE, &blocks, GOALS_FOOTER);
    Ok(LeanBundle {
        defs,
        goals,
        names: NameMap { globals: globals(p).map_err(|d| vec![d])?, goals: goal_names.clone() },
        goal_names,
        prelude_digest: *prelude,
        definitions_digest: definitions,
        rules,
        closed_test_rules: false,
    })
}

fn render_goal(rules: Rules, n: usize, o: &Obligation, prelude: &Digest, definitions: &Digest) -> Result<GoalName, Vec<Diagnostic>> {
    let g = &o.goal;
    let binders = g.binders.iter().map(|b| (&b.bv, &b.carrier));
    let hyps = g.hyps.iter().map(|h| &h.term);
    let (statement, names) = goal_statement_parts(binders, hyps, &g.claim).map_err(|e| {
        vec![Diagnostic::error(U_PRINT, o.span, format!("goal `{}` could not be printed: {}", o.id, e.0))]
    })?;
    Ok(GoalName {
        number: n,
        lean_name: format!("MakotoPkg.Goals.G{n}"),
        id: o.id.clone(),
        digest: goal_digest_with(rules, prelude, definitions, &statement),
        statement,
        binders: names
            .into_iter()
            .zip(&g.binders)
            .map(|(name, b)| (name, carrier_text(&b.carrier), b.source.clone()))
            .collect(),
        hypotheses: g.hyps.iter().enumerate().map(|(k, h)| (format!("h{}", k + 1), h.origin.clone())).collect(),
    })
}

fn globals(p: &Program) -> names::R<Vec<(String, String)>> {
    let mut out = Vec::new();
    let ok = |s: &str| names::is_ident(s);
    for t in &p.types {
        match t {
            TypeDef::Struct(s) => {
                let module = names::ident(&s.name.module, "module", s.span)?;
                let name = names::type_component(&s.name.name, s.origin, s.span)?;
                let base = format!("MakotoPkg.m_{module}.T_{name}");
                out.push((base.clone(), s.name.to_string()));
                for (i, f) in s.fields.iter().enumerate() {
                    let field = names::field_component(s, i, s.span)?;
                    out.push((format!("{base}.f_{field}"), format!("{}.{}", s.name, f.name)));
                }
            }
            TypeDef::Enum(e) => {
                let module = names::ident(&e.name.module, "module", e.span)?;
                let name = names::type_component(&e.name.name, e.origin, e.span)?;
                let base = format!("MakotoPkg.m_{module}.T_{name}");
                out.push((base.clone(), e.name.to_string()));
                for v in e.variants.iter().filter(|v| ok(v)) {
                    out.push((format!("{base}.v_{v}"), format!("{}::{v}", e.name)));
                }
            }
            _ => {}
        }
    }
    for sf in &p.spec_fns {
        if ok(&sf.name.module) {
            let name = names::spec_component(&sf.name.name, sf.span)?;
            out.push((format!("MakotoPkg.m_{}.sf_{name}", sf.name.module), sf.name.to_string()));
        }
    }
    Ok(out)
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
