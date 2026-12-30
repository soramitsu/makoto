//! Strict decoding of an Ofuda from its (already canonical) JSON value: exactly the fields of
//! the schema, the right types, the vocabulary, digests, and sets in ascending order.
//! Record-level rules that the Rust types cannot express are checked afterwards by
//! [`crate::ofuda::Ofuda::validate`].
//!
//! [0.2] The schema is chosen by `toolchain.makoto`: `"0.2.0"` adds the fields of ch. 05
//! §11.5 ([`crate::ofuda::Services`]); any other value is the 0.1 schema, in which those
//! fields are unknown (`O0603`).

use crate::codes;
use crate::inventory::{Role, SourceRecord};
use crate::names::{ObligationClass, ObligationId};
use crate::ofuda::{
    err, ArtifactRecord, Assumption, AssumptionKind, CapabilitySets, Codegen, NativeCodegen,
    EnvAssumption, ExampleRecord, ExampleUse, Exemption, InterfaceRecord, IntrinsicRecord, Kernel, Ofuda,
    ObligationRecord, PackageInfo, PackageKind, PolicyOutcome, PolicyRecord, RecipeRecord, RuntimeComponent,
    RuntimeRecord, Services, SourceMode, Sources, Status, Summary, ToolRecord, Tools, Toolchain,
    EDITABLE_REGISTRY_FORMAT_VERSION, FORMAT_VERSION, PINNED_FORMAT_VERSION,
};
use crate::{Capability, Language, Stage, FUTURE_CAPABILITIES, UNSUPPORTED_02_CAPABILITIES};
use makoto_base::{Diagnostic, Digest};
use serde_json::{Map, Value};
use std::collections::BTreeSet;
use std::fmt::Display;

type R<T> = Result<T, Diagnostic>;

fn kind(v: &Value) -> &'static str {
    match v {
        Value::Null => "null",
        Value::Bool(_) => "a Boolean",
        Value::Number(_) => "an integer",
        Value::String(_) => "a string",
        Value::Array(_) => "an array",
        Value::Object(_) => "an object",
    }
}

fn wrong(path: impl Display, expected: &str, v: &Value) -> Diagnostic {
    err(codes::OFUDA_WRONG_TYPE, path, format!("expected {expected}, found {}", kind(v)))
}

/// An object with exactly `fields`. Unknown fields are reported before missing ones, each in
/// sorted order, so the error is deterministic.
fn object<'a>(v: &'a Value, path: impl Display, fields: &[&str]) -> R<&'a Map<String, Value>> {
    let Value::Object(m) = v else {
        return Err(wrong(path, "an object", v));
    };
    if let Some(k) = m.keys().filter(|k| !fields.contains(&k.as_str())).min() {
        return Err(err(codes::OFUDA_UNKNOWN_FIELD, path, format!("unknown field `{k}`")));
    }
    // A JSON map cannot repeat keys. Once every key is recognized, equal
    // lengths establish that all the schema fields are present.
    if m.len() != fields.len() {
        if let Some(f) = fields.iter().copied().filter(|f| !m.contains_key(*f)).min() {
            return Err(err(codes::OFUDA_MISSING_FIELD, path, format!("missing field `{f}`")));
        }
    }
    Ok(m)
}

#[cfg(test)]
#[test]
fn object_reports_the_first_unknown_then_the_first_missing_field() {
    let fields = &["z", "b", "a"];
    let bad = serde_json::json!({"z": 7, "d": 1, "c": 2});
    let d = object(&bad, "sample", fields).unwrap_err();
    assert_eq!(d.code, codes::OFUDA_UNKNOWN_FIELD);
    assert!(d.message.contains("unknown field `c`"));
    let d = object(&serde_json::json!({"z": 7}), "sample", fields).unwrap_err();
    assert_eq!(d.code, codes::OFUDA_MISSING_FIELD);
    assert!(d.message.contains("missing field `a`"));
}

fn string(v: &Value, path: impl Display) -> R<&str> {
    v.as_str().ok_or_else(|| wrong(path, "a string", v))
}

fn int(v: &Value, path: &str) -> R<i64> {
    v.as_i64().ok_or_else(|| wrong(path, "an integer", v))
}

fn count(v: &Value, path: &str) -> R<u64> {
    let i = int(v, path)?;
    u64::try_from(i).map_err(|_| err(codes::OFUDA_INVALID_VALUE, path, format!("expected a non-negative integer, found {i}")))
}

fn boolean(v: &Value, path: &str) -> R<bool> {
    v.as_bool().ok_or_else(|| wrong(path, "a Boolean", v))
}

fn array(v: &Value, path: impl Display) -> R<&Vec<Value>> {
    v.as_array().ok_or_else(|| wrong(path, "an array", v))
}

fn digest(v: &Value, path: impl Display + Copy) -> R<Digest> {
    let s = string(v, path)?;
    s.parse().map_err(|_| {
        err(codes::OFUDA_BAD_DIGEST, path, format!("\"{}\" is not `sha256:` followed by 64 lower-case hex digits", s.escape_debug()))
    })
}

fn vocab<T>(v: &Value, path: impl Display + Copy, parse: impl Fn(&str) -> Option<T>, what: &str) -> R<T> {
    let s = string(v, path)?;
    parse(s).ok_or_else(|| err(codes::OFUDA_INVALID_VALUE, path, format!("\"{}\" is not {what}", s.escape_debug())))
}

/// A list of strings that is strictly ascending (a set in canonical order).
fn string_set(v: &Value, path: impl Display + Copy) -> R<BTreeSet<String>> {
    let items = array(v, path)?;
    let mut out = BTreeSet::new();
    let mut prev: Option<&str> = None;
    for (i, item) in items.iter().enumerate() {
        let s = string(item, format_args!("{path}[{i}]"))?;
        if prev.is_some_and(|p| p >= s) {
            return Err(err(codes::OFUDA_ORDER, path, "a set must be listed in ascending order without duplicates"));
        }
        prev = Some(s);
        out.insert(s.to_string());
    }
    Ok(out)
}

fn capability_set(v: &Value, path: &str, language: Language) -> R<BTreeSet<Capability>> {
    let names = string_set(v, path)?;
    let mut out = BTreeSet::new();
    for n in &names {
        match Capability::parse(n).filter(|c| c.in_language(language)) {
            Some(c) => {
                out.insert(c);
            }
            None if language.is_02() && UNSUPPORTED_02_CAPABILITIES.contains(&n.as_str()) => {
                return Err(err(codes::OFUDA_INVALID_VALUE, path, format!("capability `{n}` is not supported in 0.2")))
            }
            None if !language.is_02() && FUTURE_CAPABILITIES.contains(&n.as_str()) => {
                return Err(err(codes::OFUDA_INVALID_VALUE, path, format!("capability `{n}` is not supported in 0.1")))
            }
            None => return Err(err(codes::OFUDA_INVALID_VALUE, path, format!("unknown capability `{n}`"))),
        }
    }
    Ok(out)
}

fn obligation_id(v: &Value, path: impl Display + Copy) -> R<ObligationId> {
    let s = string(v, path)?;
    ObligationId::parse(s).map_err(|why| err(codes::OFUDA_INVALID_VALUE, path, why))
}

const TOP: &[&str] = &[
    "ofuda", "edition", "stage", "package", "entry_points", "toolchain", "sources", "interfaces",
    "core", "definitions", "base", "capabilities", "obligations", "summary", "assumptions", "examples",
    "environment", "codegen", "artifact", "package_policy",
];
/// [0.2] The top-level fields of a 0.2 certificate without and with `runtime`.
const TOP_02: &[&str] = &[
    "ofuda", "edition", "stage", "package", "entry_points", "toolchain", "sources", "interfaces",
    "core", "definitions", "base", "capabilities", "obligations", "summary", "assumptions", "examples",
    "environment", "codegen", "artifact", "package_policy", "intrinsics", "partial",
];
const TOP_02_RUNTIME: &[&str] = &[
    "ofuda", "edition", "stage", "package", "entry_points", "toolchain", "sources", "interfaces",
    "core", "definitions", "base", "capabilities", "obligations", "summary", "assumptions", "examples",
    "environment", "codegen", "artifact", "package_policy", "intrinsics", "partial", "runtime",
];
const TOOLCHAIN: &[&str] = &["makoto", "build", "kernel", "prelude", "proof_library", "portfolio", "ukehi_rules", "saniwa_profile"];
const TOOLCHAIN_02: &[&str] = &[
    "makoto", "build", "kernel", "prelude", "proof_library", "portfolio", "ukehi_rules", "saniwa_profile", "std",
    "intrinsic_contracts",
];

/// The schema a certificate's `toolchain.makoto` selects; anything but `"0.2.0"` is read by the
/// 0.1 schema (and an unknown version is then refused by comparison with the regenerated
/// toolchain identity).
fn declared_language(v: &Value) -> Language {
    match v.get("toolchain").and_then(|t| t.get("makoto")).and_then(Value::as_str) {
        Some(s) if Language::parse(s) == Some(Language::V0_2) => Language::V0_2,
        _ => Language::V0_1,
    }
}

pub(crate) fn ofuda(v: &Value) -> R<Ofuda> {
    let language = declared_language(v);
    let top = match (language, v.get("runtime").is_some()) {
        (Language::V0_2, true) => TOP_02_RUNTIME,
        (Language::V0_2, false) => TOP_02,
        _ => TOP,
    };
    let m = object(v, "$", top)?;
    let version = int(&m["ofuda"], "ofuda")?;
    if ![FORMAT_VERSION, PINNED_FORMAT_VERSION, EDITABLE_REGISTRY_FORMAT_VERSION].contains(&version) {
        return Err(err(codes::OFUDA_VERSION, "ofuda", format!("unsupported format version {version}")));
    }
    let edition = string(&m["edition"], "edition")?.to_string();
    let stage = vocab(&m["stage"], "stage", Stage::parse, "a stage S0 to S4")?;

    let p = object(&m["package"], "package", &["name", "version", "kind"])?;
    let package = PackageInfo {
        name: string(&p["name"], "package.name")?.to_string(),
        version: string(&p["version"], "package.version")?.to_string(),
        kind: vocab(&p["kind"], "package.kind", |s| match s { "bin" => Some(PackageKind::Bin), "lib" => Some(PackageKind::Lib), _ => None }, "`bin` or `lib`")?,
    };

    let entry_points = array(&m["entry_points"], "entry_points")?
        .iter()
        .enumerate()
        .map(|(i, e)| string(e, &format!("entry_points[{i}]")).map(str::to_string))
        .collect::<R<Vec<_>>>()?;

    let toolchain_fields = if language.is_02() { TOOLCHAIN_02 } else { TOOLCHAIN };
    let toolchain = toolchain_with(&m["toolchain"], "toolchain", toolchain_fields)?;

    // Version 1 binds no source lock; versions 2 and 3 require one.
    let fields: &[&str] = if version == FORMAT_VERSION { &["tree", "files"] } else { &["tree", "files", "lock"] };
    let s = object(&m["sources"], "sources", fields)?;
    let lock = || digest(&s["lock"], "sources.lock");
    let mode = match version {
        PINNED_FORMAT_VERSION => SourceMode::Pinned(lock()?),
        EDITABLE_REGISTRY_FORMAT_VERSION => SourceMode::EditableRegistry(lock()?),
        _ => SourceMode::Editable,
    };
    let mut files = Vec::new();
    for (i, f) in array(&s["files"], "sources.files")?.iter().enumerate() {
        let p = format!("sources.files[{i}]");
        let r = object(f, &p, &["path", "role", "digest"])?;
        files.push(SourceRecord {
            path: string(&r["path"], &format!("{p}.path"))?.to_string(),
            role: vocab(&r["role"], &format!("{p}.role"), Role::parse, "a source role")?,
            digest: digest(&r["digest"], &format!("{p}.digest"))?,
        });
    }
    let sources = Sources { mode, tree: digest(&s["tree"], "sources.tree")?, files };

    let mut interfaces = Vec::new();
    for (i, f) in array(&m["interfaces"], "interfaces")?.iter().enumerate() {
        let p = format!("interfaces[{i}]");
        let r = object(f, &p, &["module", "digest"])?;
        interfaces.push(InterfaceRecord {
            module: string(&r["module"], &format!("{p}.module"))?.to_string(),
            digest: digest(&r["digest"], &format!("{p}.digest"))?,
        });
    }

    let core = digest(&m["core"], "core")?;
    let definitions = digest(&m["definitions"], "definitions")?;
    let base = digest(&m["base"], "base")?;

    let c = object(&m["capabilities"], "capabilities", &["granted", "used", "reachable"])?;
    let capabilities = CapabilitySets {
        granted: capability_set(&c["granted"], "capabilities.granted", language)?,
        used: capability_set(&c["used"], "capabilities.used", language)?,
        reachable: capability_set(&c["reachable"], "capabilities.reachable", language)?,
    };

    let mut obligations = Vec::new();
    for (i, o) in array(&m["obligations"], "obligations")?.iter().enumerate() {
        obligations.push(obligation(o, i)?);
    }

    let s = object(&m["summary"], "summary", &["total", "proved", "assumed", "open"])?;
    let summary = Summary {
        total: count(&s["total"], "summary.total")?,
        proved: count(&s["proved"], "summary.proved")?,
        assumed: count(&s["assumed"], "summary.assumed")?,
        open: count(&s["open"], "summary.open")?,
    };

    let mut assumptions = Vec::new();
    for (i, a) in array(&m["assumptions"], "assumptions")?.iter().enumerate() {
        let p = format!("assumptions[{i}]");
        let r = object(a, &p, &["kind", "id", "span", "statement"])?;
        assumptions.push(Assumption {
            kind: vocab(&r["kind"], &format!("{p}.kind"), AssumptionKind::parse, "a ledger kind of 0.1 (`axiom` or `assume`)")?,
            id: string(&r["id"], &format!("{p}.id"))?.to_string(),
            span: string(&r["span"], &format!("{p}.span"))?.to_string(),
            statement: string(&r["statement"], &format!("{p}.statement"))?.to_string(),
        });
    }

    let mut examples = Vec::new();
    for (i, e) in array(&m["examples"], "examples")?.iter().enumerate() {
        examples.push(example(e, &format!("examples[{i}]"))?);
    }

    let mut environment = BTreeSet::new();
    let mut prev = None;
    for (i, e) in array(&m["environment"], "environment")?.iter().enumerate() {
        let id = vocab(e, &format!("environment[{i}]"), EnvAssumption::parse, "an environment assumption of ch. 00 §4.2")?;
        if prev.is_some_and(|p| p >= id) {
            return Err(err(codes::OFUDA_ORDER, "environment", "environment assumptions are listed once each, in the order of ch. 00 §4.2"));
        }
        prev = Some(id);
        environment.insert(id);
    }

    let codegen = codegen(&m["codegen"])?;

    let a = object(&m["artifact"], "artifact", &["name", "size", "digest"])?;
    let artifact = ArtifactRecord {
        name: string(&a["name"], "artifact.name")?.to_string(),
        size: count(&a["size"], "artifact.size")?,
        digest: digest(&a["digest"], "artifact.digest")?,
    };

    let pp = object(&m["package_policy"], "package_policy", &["digest", "verdict"])?;
    let package_policy = PolicyRecord {
        digest: digest(&pp["digest"], "package_policy.digest")?,
        verdict: vocab(
            &pp["verdict"],
            "package_policy.verdict",
            |s| match s {
                "pass" => Some(PolicyOutcome::Pass),
                "fail" => Some(PolicyOutcome::Fail),
                _ => None,
            },
            "`pass` or `fail`",
        )?,
    };

    let services = if language.is_02() { Some(services(m)?) } else { None };

    Ok(Ofuda {
        edition,
        stage,
        package,
        entry_points,
        toolchain,
        sources,
        interfaces,
        core,
        definitions,
        base,
        capabilities,
        obligations,
        summary,
        assumptions,
        examples,
        environment,
        codegen,
        artifact,
        package_policy,
        services,
    })
}

/// [0.2] The fields of ch. 05 §11.5 of a certificate already known to be 0.2 (the object
/// check above admitted exactly them).
fn services(m: &Map<String, Value>) -> R<Services> {
    let t = &m["toolchain"];
    let mut intrinsics = Vec::new();
    for (i, e) in array(&m["intrinsics"], "intrinsics")?.iter().enumerate() {
        let p = format!("intrinsics[{i}]");
        let r = object(e, &p, &["name", "contract"])?;
        intrinsics.push(IntrinsicRecord {
            name: string(&r["name"], &format!("{p}.name"))?.to_string(),
            contract: digest(&r["contract"], &format!("{p}.contract"))?,
        });
    }
    let partial = array(&m["partial"], "partial")?
        .iter()
        .enumerate()
        .map(|(i, f)| string(f, &format!("partial[{i}]")).map(str::to_string))
        .collect::<R<Vec<_>>>()?;
    let runtime = match m.get("runtime") {
        None => None,
        Some(r) => {
            let o = object(r, "runtime", &["workers", "task_stack_kib", "max_handles", "components"])?;
            let word = |key: &str| -> R<u32> {
                let n = count(&o[key], &format!("runtime.{key}"))?;
                u32::try_from(n).map_err(|_| err(codes::OFUDA_INVALID_VALUE, &format!("runtime.{key}"), "out of range"))
            };
            let mut components = Vec::new();
            for (i, c) in array(&o["components"], "runtime.components")?.iter().enumerate() {
                let p = format!("runtime.components[{i}]");
                let c = object(c, &p, &["id", "digest"])?;
                components.push(RuntimeComponent {
                    id: string(&c["id"], &format!("{p}.id"))?.to_string(),
                    digest: digest(&c["digest"], &format!("{p}.digest"))?,
                });
            }
            Some(RuntimeRecord { workers: word("workers")?, task_stack_kib: word("task_stack_kib")?, max_handles: word("max_handles")?, components })
        }
    };
    Ok(Services {
        std: digest(&t["std"], "toolchain.std")?,
        intrinsic_contracts: digest(&t["intrinsic_contracts"], "toolchain.intrinsic_contracts")?,
        intrinsics,
        partial,
        runtime,
    })
}

/// The toolchain identity with exactly `fields`: [`TOOLCHAIN`] for a 0.1 certificate (`std`
/// and `intrinsic_contracts` are then unknown fields), [`TOOLCHAIN_02`] for a 0.2 one (the 0.2
/// digests are read by [`services`]).
fn toolchain_with(v: &Value, path: &str, fields: &[&str]) -> R<Toolchain> {
    let t = object(v, path, fields)?;
    let kp = format!("{path}.kernel");
    let k = object(&t["kernel"], &kp, &["name", "version", "build"])?;
    let rules = count(&t["ukehi_rules"], &format!("{path}.ukehi_rules"))?;
    Ok(Toolchain {
        makoto: string(&t["makoto"], &format!("{path}.makoto"))?.to_string(),
        build: digest(&t["build"], &format!("{path}.build"))?,
        kernel: Kernel {
            name: string(&k["name"], &format!("{kp}.name"))?.to_string(),
            version: string(&k["version"], &format!("{kp}.version"))?.to_string(),
            build: digest(&k["build"], &format!("{kp}.build"))?,
        },
        prelude: digest(&t["prelude"], &format!("{path}.prelude"))?,
        proof_library: digest(&t["proof_library"], &format!("{path}.proof_library"))?,
        portfolio: string(&t["portfolio"], &format!("{path}.portfolio"))?.to_string(),
        ukehi_rules: u32::try_from(rules)
            .map_err(|_| err(codes::OFUDA_INVALID_VALUE, &format!("{path}.ukehi_rules"), "out of range"))?,
        saniwa_profile: string(&t["saniwa_profile"], &format!("{path}.saniwa_profile"))?.to_string(),
    })
}

fn obligation(v: &Value, index: usize) -> R<ObligationRecord> {
    // Retain the indices for diagnostics without allocating a path string
    // for every field of each successfully decoded record.
    let p = format_args!("obligations[{index}]");
    let o = object(v, p, &["id", "class", "span", "goal", "status", "evidence", "axioms", "depends_on"])?;
    let evidence = match &o["evidence"] {
        Value::Null => None,
        e => Some(digest(e, format_args!("{p}.evidence"))?),
    };
    Ok(ObligationRecord {
        id: obligation_id(&o["id"], format_args!("{p}.id"))?,
        class: vocab(&o["class"], format_args!("{p}.class"), ObligationClass::parse, "an obligation class")?,
        span: string(&o["span"], format_args!("{p}.span"))?.to_string(),
        goal: digest(&o["goal"], format_args!("{p}.goal"))?,
        status: vocab(&o["status"], format_args!("{p}.status"), Status::parse, "`proved`, `assumed` or `open`")?,
        evidence,
        axioms: string_set(&o["axioms"], format_args!("{p}.axioms"))?,
        depends_on: string_set(&o["depends_on"], format_args!("{p}.depends_on"))?,
    })
}

fn example(v: &Value, p: &str) -> R<ExampleRecord> {
    let e = object(v, p, &["function", "positive", "negative", "exempt"])?;
    let uses = |key: &str| -> R<Vec<ExampleUse>> {
        let mut out = Vec::new();
        for (j, u) in array(&e[key], &format!("{p}.{key}"))?.iter().enumerate() {
            let q = format!("{p}.{key}[{j}]");
            let r = object(u, &q, &["example", "goals"])?;
            let mut goals = Vec::new();
            for (k, g) in array(&r["goals"], &format!("{q}.goals"))?.iter().enumerate() {
                goals.push(obligation_id(g, &format!("{q}.goals[{k}]"))?);
            }
            out.push(ExampleUse { example: string(&r["example"], &format!("{q}.example"))?.to_string(), goals });
        }
        Ok(out)
    };
    let exempt = match &e["exempt"] {
        Value::Null => None,
        x => Some(vocab(x, &format!("{p}.exempt"), Exemption::parse, "an exemption reason (\"singleton outcome\")")?),
    };
    Ok(ExampleRecord {
        function: string(&e["function"], &format!("{p}.function"))?.to_string(),
        positive: uses("positive")?,
        negative: uses("negative")?,
        exempt,
    })
}

fn codegen(v: &Value) -> R<Codegen> {
    if v.get("evidence_kind").and_then(Value::as_str) == Some("canonical-core-rebuild") {
        let c = object(v, "codegen", &["evidence_kind", "reproducible"])?;
        return Ok(Codegen { native: None, reproducible: boolean(&c["reproducible"], "codegen.reproducible")? });
    }
    let c = object(v, "codegen", &["evidence_kind", "target", "generated_c", "recipe", "tools", "reproducible"])?;
    let r = object(&c["recipe"], "codegen.recipe", &["id", "digest"])?;
    let t = object(&c["tools"], "codegen.tools", &["cc", "linker", "sdk"])?;
    let tool = |key: &str| -> R<ToolRecord> {
        let p = format!("codegen.tools.{key}");
        let x = object(&t[key], &p, &["version", "digest"])?;
        Ok(ToolRecord {
            version: string(&x["version"], &format!("{p}.version"))?.to_string(),
            digest: digest(&x["digest"], &format!("{p}.digest"))?,
        })
    };
    if string(&c["evidence_kind"], "codegen.evidence_kind")? != "trusted-native-rebuild" {
        return Err(err(codes::OFUDA_INVALID_VALUE, "codegen.evidence_kind", "unsupported rebuild evidence kind"));
    }
    let native = NativeCodegen {
        target: string(&c["target"], "codegen.target")?.to_string(),
        generated_c: digest(&c["generated_c"], "codegen.generated_c")?,
        recipe: RecipeRecord {
            id: string(&r["id"], "codegen.recipe.id")?.to_string(),
            digest: digest(&r["digest"], "codegen.recipe.digest")?,
        },
        tools: Tools { cc: tool("cc")?, linker: tool("linker")?, sdk: tool("sdk")? },
    };
    Ok(Codegen {
        native: Some(native),
        reproducible: boolean(&c["reproducible"], "codegen.reproducible")?,
    })
}
