//! Comparison of a regenerated Ofuda with a presented one (`kotowari/05-toolchain.md` §6.3):
//! every normative field that differs is listed.
//!
//! Every field is normative except `obligations[].evidence`, which only identifies the
//! evidence that was selected. The fields are grouped by the verification step that can
//! regenerate them, so that a verifier compares each group as soon as it has it
//! ([`compare_parts`]) and never compares a status before replay or an artifact before the
//! rebuild:
//!
//! | [`Part`] | Step | Fields |
//! | --- | --- | --- |
//! | `Source` | 4 | `ofuda` (the format version, which is the source mode), `edition`, `stage`, `package`, `entry_points`, `toolchain` ([0.2] with `std` and `intrinsic_contracts`), `sources`, `interfaces`, `core`, `definitions`, `base`, `capabilities`, [0.2] `intrinsics`, `partial`, `runtime`, the goal list (`obligations[]` ids and order, `class`, `span`, `goal`), `assumptions`, `examples`, `environment`, `codegen.evidence_kind`, `codegen.target` |
//! | `Replay` | 5 | `obligations[].status`, `.axioms`, `.depends_on`, `summary` |
//! | `Native` | 7 | `codegen.generated_c`, `codegen.recipe`, `codegen.tools`, `codegen.reproducible`, `artifact` |
//! | `Policy` | 6 | `package_policy` (the recomputed package policy's digest and verdict) |
//!
//! The verifier selects its stage and native target locally before inspecting build tools.
//! Step 4 can therefore compare `codegen.evidence_kind` and `codegen.target` immediately.
//! Step 7 measures the tools, rebuilds for that target and compares the artifact bytes.
//!
//! Keyed lists are matched by key — `sources.files` by path, `interfaces` by module,
//! `obligations` and `assumptions` by id, `examples` by function — so that a missing entry,
//! an extra entry, a changed entry and a reordering are each reported as such. The goal list
//! must be equal: same ids, same goal digests, none missing, none extra, same order.
//!
//! [0.2] `intrinsics` is matched by name and `runtime.components` by id; `partial` is a list of
//! names, each missing or extra name reported, and a reordering too (production order is
//! normative). A `runtime` present on one side only is one mismatch of the whole field. The
//! runtime configuration and component digests are source fields: a changed `[runtime]` or a
//! different runtime build is refused at step 4, before the artifact is rebuilt (ch. 09 §4).

use crate::ofuda::{ObligationRecord, Ofuda};
use crate::{canon, codes};
use makoto_base::{Diagnostic, Span};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

/// A group of normative fields (see the module documentation).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Part {
    Source,
    Replay,
    Native,
    Policy,
}

impl Part {
    pub const ALL: [Part; 4] = [Part::Source, Part::Replay, Part::Native, Part::Policy];
}

/// One difference.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mismatch {
    pub part: Part,
    /// [`codes::FIELD_DIFFERS`], [`codes::ENTRY_MISSING`], [`codes::ENTRY_EXTRA`] or
    /// [`codes::ORDER_DIFFERS`].
    pub code: &'static str,
    /// The field, e.g. `toolchain.kernel.build`, `obligations[main::f#s3.bounds.1].goal`,
    /// `sources.files[src/main.mkt]`.
    pub field: String,
    /// Canonical JSON of the regenerated value; `None` when absent there.
    pub regenerated: Option<String>,
    /// Canonical JSON of the presented value; `None` when absent there.
    pub presented: Option<String>,
}

impl Mismatch {
    pub fn to_diagnostic(&self) -> Diagnostic {
        let what = match self.code {
            codes::ENTRY_MISSING => "is missing from the presented Ofuda",
            codes::ENTRY_EXTRA => "is in the presented Ofuda but was not regenerated",
            codes::ORDER_DIFFERS => "is in a different order",
            _ => "differs from what was regenerated",
        };
        Diagnostic::error(self.code, Span::DUMMY, format!("Ofuda field `{}` {what}", self.field))
            .with_note(format!("regenerated: {}", self.regenerated.as_deref().unwrap_or("absent")))
            .with_note(format!("presented:   {}", self.presented.as_deref().unwrap_or("absent")))
    }
}

/// Compare every normative field.
pub fn compare(regenerated: &Ofuda, presented: &Ofuda) -> Vec<Mismatch> {
    compare_parts(regenerated, presented, &Part::ALL)
}

/// Compare the normative fields of the given parts only. The result lists mismatches part by
/// part in the order of `parts`, each part in a fixed field order.
pub fn compare_parts(regenerated: &Ofuda, presented: &Ofuda, parts: &[Part]) -> Vec<Mismatch> {
    // Typed equality is sufficient to skip both JSON trees. On any difference
    // let the detailed comparison decide which fields and orders are normative.
    if parts.iter().all(|part| match part {
        Part::Source => same_source(regenerated, presented),
        Part::Replay => regenerated.summary == presented.summary
            && regenerated.obligations.len() == presented.obligations.len()
            && regenerated.obligations.iter().zip(&presented.obligations).all(|(a, b)| a.id == b.id && same_replay(a, b)),
        Part::Native => regenerated.codegen == presented.codegen && regenerated.artifact == presented.artifact,
        Part::Policy => regenerated.package_policy == presented.package_policy,
    }) {
        return Vec::new();
    }

    // Different ID sequences need the full lists to report presence and
    // relative order. With aligned IDs only the changed rows can contribute.
    let source = parts.contains(&Part::Source);
    let replay = parts.contains(&Part::Replay);
    let mut changed = BTreeSet::new();
    if source || replay {
        let a = &regenerated.obligations;
        let b = &presented.obligations;
        if a.len() != b.len() {
            return compare_json(regenerated, presented, parts);
        }
        for (r, p) in a.iter().zip(b) {
            if r.id != p.id {
                return compare_json(regenerated, presented, parts);
            }
            if (source && !same_goal(r, p)) || (replay && !same_replay(r, p)) {
                changed.insert(r.id.as_str());
            }
        }
    }
    let mut r = regenerated.metadata_json();
    let mut p = presented.metadata_json();
    if !changed.is_empty() {
        // Even for an unvalidated list with duplicate IDs, compare the
        // first occurrence of a changed ID, as the full JSON index does.
        let mut ra = Vec::with_capacity(changed.len());
        let mut pa = Vec::with_capacity(changed.len());
        for (a, b) in regenerated.obligations.iter().zip(&presented.obligations) {
            if changed.remove(a.id.as_str()) {
                ra.push(a.to_json());
                pa.push(b.to_json());
                if changed.is_empty() {
                    break;
                }
            }
        }
        r["obligations"] = Value::Array(ra);
        p["obligations"] = Value::Array(pa);
    }
    compare_fields(&r, &p, parts)
}

fn same_goal(a: &ObligationRecord, b: &ObligationRecord) -> bool {
    let ObligationRecord { id, class, span, goal, status: _, evidence: _, axioms: _, depends_on: _ } = a;
    *id == b.id && *class == b.class && *span == b.span && *goal == b.goal
}

fn same_replay(a: &ObligationRecord, b: &ObligationRecord) -> bool {
    a.status == b.status && a.axioms == b.axioms && a.depends_on == b.depends_on
}

// The verifier has yet to replay the obligations or rebuild the artifact at step 4.
// Destructure exhaustively so that adding a field requires reviewing its role here.
fn same_source(a: &Ofuda, b: &Ofuda) -> bool {
    let Ofuda {
        edition, stage, package, entry_points, toolchain, sources, interfaces, core,
        definitions, base, capabilities, obligations, assumptions, examples, environment,
        codegen, services, summary: _, artifact: _, package_policy: _,
    } = a;
    *edition == b.edition
        && *stage == b.stage
        && *package == b.package
        && *entry_points == b.entry_points
        && *toolchain == b.toolchain
        && *sources == b.sources
        && *interfaces == b.interfaces
        && *core == b.core
        && *definitions == b.definitions
        && *base == b.base
        && *capabilities == b.capabilities
        && *services == b.services
        && *assumptions == b.assumptions
        && *examples == b.examples
        && *environment == b.environment
        && codegen.evidence_kind() == b.codegen.evidence_kind()
        && codegen.native.as_ref().map(|n| &n.target) == b.codegen.native.as_ref().map(|n| &n.target)
        && obligations.len() == b.obligations.len()
        && obligations.iter().zip(&b.obligations).all(|(a, b)| same_goal(a, b))
}

fn compare_json(regenerated: &Ofuda, presented: &Ofuda, parts: &[Part]) -> Vec<Mismatch> {
    compare_fields(&regenerated.to_json(), &presented.to_json(), parts)
}

fn compare_fields(r: &Value, p: &Value, parts: &[Part]) -> Vec<Mismatch> {
    let mut out = Vec::new();
    for part in parts {
        let mut cx = Cx { part: *part, out: &mut out };
        match part {
            Part::Source => {
                for key in ["ofuda", "edition", "stage", "package", "entry_points", "toolchain"] {
                    cx.diff(key, &r[key], &p[key]);
                }
                cx.diff("sources.tree", &r["sources"]["tree"], &p["sources"]["tree"]);
                cx.diff("sources.lock", &r["sources"]["lock"], &p["sources"]["lock"]);
                cx.keyed("sources.files", &r["sources"]["files"], &p["sources"]["files"], "path", None, false);
                cx.keyed("interfaces", &r["interfaces"], &p["interfaces"], "module", None, false);
                for key in ["core", "definitions", "base", "capabilities"] {
                    cx.diff(key, &r[key], &p[key]);
                }
                cx.keyed("intrinsics", &r["intrinsics"], &p["intrinsics"], "name", None, false);
                cx.names("partial", &r["partial"], &p["partial"]);
                match (&r["runtime"], &p["runtime"]) {
                    (Value::Object(_), Value::Object(_)) => {
                        for key in ["workers", "task_stack_kib", "max_handles"] {
                            cx.diff(&format!("runtime.{key}"), &r["runtime"][key], &p["runtime"][key]);
                        }
                        let (rc, pc) = (&r["runtime"]["components"], &p["runtime"]["components"]);
                        cx.keyed("runtime.components", rc, pc, "id", None, false);
                    }
                    (a, b) => cx.diff("runtime", a, b),
                }
                cx.keyed("obligations", &r["obligations"], &p["obligations"], "id", Some(&["class", "span", "goal"]), true);
                cx.keyed("assumptions", &r["assumptions"], &p["assumptions"], "id", None, true);
                cx.keyed("examples", &r["examples"], &p["examples"], "function", None, false);
                cx.diff("environment", &r["environment"], &p["environment"]);
                for key in ["evidence_kind", "target"] {
                    cx.diff(&format!("codegen.{key}"), &r["codegen"][key], &p["codegen"][key]);
                }
            }
            Part::Replay => {
                cx.matched_fields("obligations", &r["obligations"], &p["obligations"], "id", &["status", "axioms", "depends_on"]);
                cx.diff("summary", &r["summary"], &p["summary"]);
            }
            Part::Native => {
                for key in ["generated_c", "recipe", "tools", "reproducible"] {
                    cx.diff(&format!("codegen.{key}"), &r["codegen"][key], &p["codegen"][key]);
                }
                cx.diff("artifact", &r["artifact"], &p["artifact"]);
            }
            Part::Policy => cx.diff("package_policy", &r["package_policy"], &p["package_policy"]),
        }
    }
    out
}

struct Cx<'a> {
    part: Part,
    out: &'a mut Vec<Mismatch>,
}

impl Cx<'_> {
    fn push(&mut self, code: &'static str, field: String, r: Option<&Value>, p: Option<&Value>) {
        self.out.push(Mismatch { part: self.part, code, field, regenerated: r.map(canon), presented: p.map(canon) });
    }

    /// Recurse through objects with equal key sets down to differing leaves; compare anything
    /// else (arrays, scalars) as a whole.
    fn diff(&mut self, field: &str, r: &Value, p: &Value) {
        if r == p {
            return;
        }
        if let (Value::Object(a), Value::Object(b)) = (r, p) {
            let mut ka: Vec<&String> = a.keys().collect();
            let mut kb: Vec<&String> = b.keys().collect();
            ka.sort();
            kb.sort();
            if ka == kb {
                for k in ka {
                    self.diff(&format!("{field}.{k}"), &a[k.as_str()], &b[k.as_str()]);
                }
                return;
            }
        }
        self.push(codes::FIELD_DIFFERS, field.to_string(), Some(r), Some(p));
    }

    /// A list keyed by `key`: missing, extra and (if `ordered`) reordered entries, then the
    /// fields of each common entry — all of them, or only `fields`.
    fn keyed(&mut self, field: &str, r: &Value, p: &Value, key: &str, fields: Option<&[&str]>, ordered: bool) {
        if r == p {
            return;
        }
        let (ra, pa) = (as_list(r), as_list(p));
        let rk = index(ra, key);
        let pk = index(pa, key);
        for (k, i) in &rk {
            if !pk.contains_key(k) {
                self.push(codes::ENTRY_MISSING, format!("{field}[{k}]"), Some(&ra[*i]), None);
            }
        }
        for (k, i) in &pk {
            if !rk.contains_key(k) {
                self.push(codes::ENTRY_EXTRA, format!("{field}[{k}]"), None, Some(&pa[*i]));
            }
        }
        if ordered {
            let common_r: Vec<String> = keys_in_order(ra, key).into_iter().filter(|k| pk.contains_key(k)).collect();
            let common_p: Vec<String> = keys_in_order(pa, key).into_iter().filter(|k| rk.contains_key(k)).collect();
            if common_r != common_p {
                let show = |v: &[String]| Value::Array(v.iter().cloned().map(Value::String).collect());
                self.push(codes::ORDER_DIFFERS, field.to_string(), Some(&show(&common_r)), Some(&show(&common_p)));
            }
        }
        for (k, i) in &rk {
            let Some(j) = pk.get(k) else { continue };
            let (a, b) = (&ra[*i], &pa[*j]);
            match fields {
                None => self.diff(&format!("{field}[{k}]"), a, b),
                Some(fs) => {
                    for f in fs {
                        self.diff(&format!("{field}[{k}].{f}"), &a[*f], &b[*f]);
                    }
                }
            }
        }
    }

    /// [0.2] A list of unique names in a normative order: missing, extra and reordered names.
    fn names(&mut self, field: &str, r: &Value, p: &Value) {
        if r == p {
            return;
        }
        let text = |v: &Value| v.as_str().map(str::to_owned).unwrap_or_else(|| canon(v));
        let (ra, pa): (Vec<String>, Vec<String>) = (as_list(r).iter().map(text).collect(), as_list(p).iter().map(text).collect());
        // Index membership only. The original lists determine diagnostic order.
        let rk: BTreeSet<_> = ra.iter().collect();
        let pk: BTreeSet<_> = pa.iter().collect();
        for (k, v) in ra.iter().zip(as_list(r)) {
            if !pk.contains(k) {
                self.push(codes::ENTRY_MISSING, format!("{field}[{k}]"), Some(v), None);
            }
        }
        for (k, v) in pa.iter().zip(as_list(p)) {
            if !rk.contains(k) {
                self.push(codes::ENTRY_EXTRA, format!("{field}[{k}]"), None, Some(v));
            }
        }
        let common_r: Vec<&String> = ra.iter().filter(|k| pk.contains(k)).collect();
        let common_p: Vec<&String> = pa.iter().filter(|k| rk.contains(k)).collect();
        if common_r != common_p {
            let show = |v: &[&String]| Value::Array(v.iter().map(|s| Value::String((*s).clone())).collect());
            self.push(codes::ORDER_DIFFERS, field.to_string(), Some(&show(&common_r)), Some(&show(&common_p)));
        }
    }

    /// Only the given fields of entries present on both sides (presence and order belong to
    /// another part).
    fn matched_fields(&mut self, field: &str, r: &Value, p: &Value, key: &str, fields: &[&str]) {
        let (ra, pa) = (as_list(r), as_list(p));
        let pk = index(pa, key);
        for (k, i) in index(ra, key) {
            if let Some(j) = pk.get(&k) {
                for f in fields {
                    self.diff(&format!("{field}[{k}].{f}"), &ra[i][*f], &pa[*j][*f]);
                }
            }
        }
    }
}

fn as_list(v: &Value) -> &[Value] {
    v.as_array().map(Vec::as_slice).unwrap_or(&[])
}

fn key_of(v: &Value, key: &str) -> String {
    match &v[key] {
        Value::String(s) => s.clone(),
        other => canon(other),
    }
}

/// Key → first index (duplicates cannot occur in validated certificates).
fn index(list: &[Value], key: &str) -> BTreeMap<String, usize> {
    let mut m = BTreeMap::new();
    for (i, v) in list.iter().enumerate() {
        m.entry(key_of(v, key)).or_insert(i);
    }
    m
}

fn keys_in_order(list: &[Value], key: &str) -> Vec<String> {
    list.iter().map(|v| key_of(v, key)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ofuda::Status;
    use crate::testutil::{d, sample_ofuda};
    use crate::Stage;

    fn fields(m: &[Mismatch]) -> Vec<(&'static str, String)> {
        m.iter().map(|m| (m.code, m.field.clone())).collect()
    }

    #[test]
    fn identical_certificates_have_no_mismatch() {
        let o = sample_ofuda();
        assert!(compare(&o, &o.clone()).is_empty());
        let o = crate::testutil::sample_ofuda_02();
        assert!(compare(&o, &o.clone()).is_empty());
    }

    #[test]
    fn separate_verification_steps_match_the_json_comparison() {
        let o = crate::testutil::sample_ofuda_02();
        let check = |p: &Ofuda| {
            let all = compare_json(&o, p, &Part::ALL);
            assert_eq!(compare(&o, p), all);
            for part in Part::ALL {
                let expected: Vec<_> = all.iter().filter(|m| m.part == part).cloned().collect();
                assert_eq!(compare_parts(&o, p, &[part]), expected);
            }
        };
        let mut p = o.clone();
        check(&p);
        p.obligations[0].evidence = Some(d(4242));
        p.obligations.swap(0, 1);
        p.codegen.native.as_mut().unwrap().target = "another-target".into();
        check(&p);
        p.obligations[0].status = Status::Assumed;
        p.obligations[1].axioms.clear();
        p.codegen.native = None;
        p.package_policy.verdict = crate::ofuda::PolicyOutcome::Fail;
        check(&p);
        let mut p = o.clone();
        p.summary.proved -= 1;
        p.artifact.size += 1;
        check(&p);
    }

    #[test]
    fn sparse_comparison_matches_full_rows_in_every_part_and_order() {
        let mut a = sample_ofuda();
        a.obligations.reverse();
        let mut b = a.clone();
        b.obligations[0].status = Status::Open;
        b.obligations[0].axioms.insert("new".into());
        b.obligations[0].goal = d(808);
        b.obligations[1].evidence = Some(d(809));
        b.obligations[1].span.push('0');
        b.obligations[1].depends_on.insert("main::assumption".into());
        b.summary.open += 1;
        b.artifact.size += 1;
        b.package_policy.digest = d(810);
        let check = |a: &Ofuda, b: &Ofuda| {
            let order = [Part::Replay, Part::Native, Part::Source, Part::Policy, Part::Replay];
            for mask in 0..1 << order.len() {
                let parts: Vec<_> = order.iter().enumerate()
                    .filter_map(|(i, &part)| (mask & (1 << i) != 0).then_some(part)).collect();
                assert_eq!(compare_parts(a, b, &parts), compare_json(a, b, &parts));
            }
        };
        check(&a, &b);
        // The first occurrence wins even if only the second copy differs.
        for first in [a.obligations[0].clone(), a.obligations[1].clone()] {
            a.obligations.insert(0, first.clone());
            b.obligations.insert(0, first);
        }
        check(&a, &b);
        b.obligations.reverse();
        check(&a, &b);
        b.obligations.pop();
        check(&a, &b);
    }

    #[test]
    fn source_equality_before_replay_checks_each_goal_in_order() {
        let o = crate::testutil::sample_ofuda_02();
        let mut source = o.clone();
        for goal in &mut source.obligations {
            goal.status = Status::Open;
            goal.evidence = None;
            goal.axioms.clear();
            goal.depends_on.clear();
        }
        source.summary = crate::ofuda::Summary::of(&source.obligations);
        source.codegen.native.as_mut().unwrap().generated_c = d(999);
        source.codegen.reproducible = false;
        source.artifact.size = 0;
        source.package_policy.verdict = crate::ofuda::PolicyOutcome::Fail;
        assert!(same_source(&source, &o));
        assert!(compare_json(&source, &o, &[Part::Source]).is_empty());

        let changed = |edit: fn(&mut Ofuda)| {
            let mut p = o.clone();
            edit(&mut p);
            let expected = compare_json(&source, &p, &[Part::Source]);
            assert!(!expected.is_empty());
            assert_eq!(compare_parts(&source, &p, &[Part::Source]), expected);
        };
        changed(|p| { p.obligations.pop(); });
        changed(|p| p.obligations.swap(0, 1));
        changed(|p| p.obligations[0].id = crate::ObligationId::parse("main::main#s9.overflow.1").unwrap());
        changed(|p| p.obligations[0].class = p.obligations[1].class);
        changed(|p| p.obligations[0].span.push('1'));
        changed(|p| p.obligations[0].goal = d(999));
        changed(|p| p.codegen.native.as_mut().unwrap().target.push('1'));
        changed(|p| p.codegen.native = None);

        // A stricter equality test may defer to the JSON comparator for unordered keys.
        let mut reordered = o.clone();
        reordered.sources.files.reverse();
        assert!(!same_source(&source, &reordered));
        assert!(compare_parts(&source, &reordered, &[Part::Source]).is_empty());
    }

    #[test]
    fn partial_name_diagnostics_preserve_list_order() {
        let mut o = crate::testutil::sample_ofuda_02();
        let mut p = o.clone();
        o.services.as_mut().unwrap().partial = ["z", "one", "a", "two"].map(String::from).into();
        p.services.as_mut().unwrap().partial = ["two", "y", "b", "one"].map(String::from).into();
        let m = compare_parts(&o, &p, &[Part::Source]);
        assert_eq!(fields(&m), vec![
            (codes::ENTRY_MISSING, "partial[z]".into()),
            (codes::ENTRY_MISSING, "partial[a]".into()),
            (codes::ENTRY_EXTRA, "partial[y]".into()),
            (codes::ENTRY_EXTRA, "partial[b]".into()),
            (codes::ORDER_DIFFERS, "partial".into()),
        ]);
        assert_eq!(m[4].regenerated.as_deref(), Some(r#"["one","two"]"#));
        assert_eq!(m[4].presented.as_deref(), Some(r#"["two","one"]"#));
    }

    /// ch. 09 §4: each tampering with a 0.2 field is a source mismatch (verify step 4).
    #[test]
    fn the_02_fields_are_source_fields() {
        use crate::ofuda::{IntrinsicRecord, RuntimeComponent};
        let o = crate::testutil::sample_ofuda_02();
        let tampered = |f: &dyn Fn(&mut crate::ofuda::Services)| {
            let mut p = o.clone();
            f(p.services.as_mut().unwrap());
            let m = compare(&o, &p);
            assert!(m.iter().all(|m| m.part == Part::Source), "{m:?}");
            assert_eq!(compare_parts(&o, &p, &[Part::Replay, Part::Native, Part::Policy]), vec![]);
            fields(&m)
        };
        assert_eq!(tampered(&|s| { s.intrinsics.remove(0); }), vec![(codes::ENTRY_MISSING, "intrinsics[os_recv]".into())]);
        assert_eq!(
            tampered(&|s| s.intrinsics.push(IntrinsicRecord { name: "vec_try_reserve<u64>".into(), contract: d(9) })),
            vec![(codes::ENTRY_EXTRA, "intrinsics[vec_try_reserve<u64>]".into())]
        );
        assert_eq!(tampered(&|s| s.intrinsics[1].contract = d(9)), vec![(codes::FIELD_DIFFERS, "intrinsics[vec_try_reserve<u8>].contract".into())]);
        assert_eq!(tampered(&|s| { s.partial.remove(1); }), vec![(codes::ENTRY_MISSING, "partial[main::serve]".into())]);
        assert_eq!(tampered(&|s| s.partial.push("main::extra".into())), vec![(codes::ENTRY_EXTRA, "partial[main::extra]".into())]);
        assert_eq!(tampered(&|s| s.partial.reverse()), vec![(codes::ORDER_DIFFERS, "partial".into())]);
        let rt = |f: &dyn Fn(&mut crate::ofuda::RuntimeRecord)| tampered(&|s| f(s.runtime.as_mut().unwrap()));
        assert_eq!(rt(&|r| r.task_stack_kib = 512), vec![(codes::FIELD_DIFFERS, "runtime.task_stack_kib".into())]);
        assert_eq!(rt(&|r| r.workers = 2), vec![(codes::FIELD_DIFFERS, "runtime.workers".into())]);
        assert_eq!(rt(&|r| r.max_handles = 128), vec![(codes::FIELD_DIFFERS, "runtime.max_handles".into())]);
        assert_eq!(rt(&|r| r.components[1].digest = d(9)), vec![(codes::FIELD_DIFFERS, "runtime.components[host-runtime/2].digest".into())]);
        assert_eq!(rt(&|r| { r.components.remove(2); }), vec![(codes::ENTRY_MISSING, "runtime.components[scheduler/1]".into())]);
        assert_eq!(
            rt(&|r| r.components.push(RuntimeComponent { id: "openssl".into(), digest: d(9) })),
            vec![(codes::ENTRY_EXTRA, "runtime.components[openssl]".into())]
        );
        // A release with the static OpenSSL provider names its lock. A verifier with another
        // provider, or a certificate that hides or adds one, differs at the source step.
        let provider = |value| RuntimeComponent { id: "unix-static-crypto/1".into(), digest: d(value) };
        let mut linked = o.clone();
        linked.services.as_mut().unwrap().runtime.as_mut().unwrap().components.push(provider(1));
        let mut substitute = linked.clone();
        substitute.services.as_mut().unwrap().runtime.as_mut().unwrap().components.last_mut().unwrap().digest = d(2);
        let named = "runtime.components[unix-static-crypto/1]";
        assert_eq!(fields(&compare(&linked, &substitute)), vec![(codes::FIELD_DIFFERS, format!("{named}.digest"))]);
        assert_eq!(fields(&compare(&linked, &o)), vec![(codes::ENTRY_MISSING, named.into())]);
        assert_eq!(fields(&compare(&o, &linked)), vec![(codes::ENTRY_EXTRA, named.into())]);
        assert_eq!(tampered(&|s| s.runtime = None), vec![(codes::FIELD_DIFFERS, "runtime".into())]);
        assert_eq!(tampered(&|s| s.std = d(9)), vec![(codes::FIELD_DIFFERS, "toolchain.std".into())]);
        assert_eq!(tampered(&|s| s.intrinsic_contracts = d(9)), vec![(codes::FIELD_DIFFERS, "toolchain.intrinsic_contracts".into())]);
        // A 0.1 certificate presented where a 0.2 one was regenerated differs in the toolchain
        // and every 0.2 field.
        let m = compare_parts(&o, &sample_ofuda(), &[Part::Source]);
        assert!(m.iter().any(|m| m.field == "toolchain"), "{m:?}");
        assert!(m.iter().any(|m| m.field == "runtime"), "{m:?}");
    }

    #[test]
    fn the_source_mode_is_a_source_field() {
        let o = sample_ofuda();
        let mut p = o.clone();
        p.sources.mode = crate::ofuda::SourceMode::EditableRegistry(d(241));
        let m = compare(&o, &p);
        assert_eq!(fields(&m), vec![(codes::FIELD_DIFFERS, "ofuda".into()), (codes::FIELD_DIFFERS, "sources.lock".into())]);
        assert!(m.iter().all(|m| m.part == Part::Source));
        assert_eq!((m[0].regenerated.as_deref(), m[0].presented.as_deref()), (Some("1"), Some("3")));
        assert_eq!((m[1].regenerated.as_deref(), m[1].presented.as_deref()), (Some("null"), Some(format!("\"{}\"", d(241)).as_str())));
    }

    #[test]
    fn evidence_digests_are_not_normative() {
        let o = sample_ofuda();
        let mut p = o.clone();
        p.obligations[0].evidence = Some(d(4242));
        assert!(compare(&o, &p).is_empty());
    }

    #[test]
    fn an_obligation_removed_is_a_goal_list_mismatch() {
        let o = sample_ofuda();
        let mut p = o.clone();
        let removed = p.obligations.remove(1);
        let m = compare_parts(&o, &p, &[Part::Source]);
        assert_eq!(fields(&m), vec![(codes::ENTRY_MISSING, format!("obligations[{}]", removed.id))]);
        assert!(m[0].presented.is_none() && m[0].regenerated.is_some());
        // Presence belongs to the source part: replay compares statuses of common entries only
        // (the tamperer left the summary as it was, so it still matches).
        assert!(compare_parts(&o, &p, &[Part::Replay]).is_empty());
        // A summary edited to match is caught as well.
        p.summary = crate::ofuda::Summary::of(&p.obligations);
        let m = compare_parts(&o, &p, &[Part::Replay]);
        assert_eq!(fields(&m), vec![(codes::FIELD_DIFFERS, "summary.proved".into()), (codes::FIELD_DIFFERS, "summary.total".into())]);
    }

    #[test]
    fn extra_reordered_and_changed_goals() {
        let o = sample_ofuda();
        let mut p = o.clone();
        let mut extra = p.obligations[0].clone();
        extra.id = crate::ObligationId::parse("main::main#s9.overflow.1").unwrap();
        p.obligations.push(extra);
        p.obligations.swap(0, 1);
        p.obligations[0].goal = d(999);
        let m = compare_parts(&o, &p, &[Part::Source]);
        let f = fields(&m);
        assert!(f.contains(&(codes::ENTRY_EXTRA, "obligations[main::main#s9.overflow.1]".into())), "{f:?}");
        assert!(f.contains(&(codes::ORDER_DIFFERS, "obligations".into())), "{f:?}");
        let changed = format!("obligations[{}].goal", p.obligations[0].id);
        assert!(f.contains(&(codes::FIELD_DIFFERS, changed)), "{f:?}");
    }

    #[test]
    fn stage_entry_point_and_tool_identity_edits() {
        let o = sample_ofuda();
        let mut p = o.clone();
        p.stage = Stage::S1;
        p.entry_points = vec!["main::start".into()];
        p.toolchain.kernel.build = d(31);
        p.codegen.native.as_mut().unwrap().tools.cc.version = "Apple clang 99".into();
        let f = fields(&compare(&o, &p));
        assert_eq!(
            f,
            vec![
                (codes::FIELD_DIFFERS, "stage".into()),
                (codes::FIELD_DIFFERS, "entry_points".into()),
                (codes::FIELD_DIFFERS, "toolchain.kernel.build".into()),
                (codes::FIELD_DIFFERS, "codegen.tools.cc.version".into()),
            ]
        );
        assert_eq!(compare(&o, &p)[3].part, Part::Native);
    }

    #[test]
    fn sources_interfaces_and_parts() {
        let o = sample_ofuda();
        let mut p = o.clone();
        p.sources.files[2].digest = d(5);
        p.interfaces[0].digest = d(6);
        p.sources.files.remove(0);
        p.obligations[0].status = Status::Assumed;
        p.obligations[0].axioms.clear();
        p.artifact.size += 1;
        p.package_policy.digest = d(7);
        let all = compare(&o, &p);
        let f = fields(&all);
        let first = &o.sources.files[0].path;
        let changed = &o.sources.files[2].path;
        assert!(f.contains(&(codes::ENTRY_MISSING, format!("sources.files[{first}]"))), "{f:?}");
        assert!(f.contains(&(codes::FIELD_DIFFERS, format!("sources.files[{changed}].digest"))), "{f:?}");
        assert!(f.contains(&(codes::FIELD_DIFFERS, "interfaces[main].digest".into())), "{f:?}");
        let id = &o.obligations[0].id;
        assert!(f.contains(&(codes::FIELD_DIFFERS, format!("obligations[{id}].status"))), "{f:?}");
        assert!(f.contains(&(codes::FIELD_DIFFERS, format!("obligations[{id}].axioms"))), "{f:?}");
        assert!(f.contains(&(codes::FIELD_DIFFERS, "artifact.size".into())), "{f:?}");
        assert!(f.contains(&(codes::FIELD_DIFFERS, "package_policy.digest".into())), "{f:?}");
        // The base digest is a source field; dependencies are compared after replay.
        let mut q = o.clone();
        q.base = d(8);
        q.obligations[1].depends_on.insert("main::ax".into());
        assert_eq!(fields(&compare_parts(&o, &q, &[Part::Source])), vec![(codes::FIELD_DIFFERS, "base".into())]);
        let id1 = &o.obligations[1].id;
        assert_eq!(fields(&compare_parts(&o, &q, &[Part::Replay])), vec![(codes::FIELD_DIFFERS, format!("obligations[{id1}].depends_on"))]);
        // Each part reports only its own fields.
        assert!(compare_parts(&o, &p, &[Part::Source]).iter().all(|m| m.part == Part::Source && !m.field.contains("status")));
        assert!(compare_parts(&o, &p, &[Part::Native]).iter().all(|m| m.field.starts_with("artifact") || m.field.starts_with("codegen")));
        assert_eq!(compare_parts(&o, &p, &[Part::Policy]).len(), 1);
        assert_eq!(compare_parts(&o, &p, &[]), vec![]);
        // Diagnostics carry the stable codes.
        assert_eq!(all[0].to_diagnostic().code, all[0].code);
    }

    #[test]
    fn examples_and_ledger_are_compared() {
        let o = sample_ofuda();
        let mut p = o.clone();
        p.examples[1].exempt = None;
        p.examples[0].negative.clear();
        let f = fields(&compare(&o, &p));
        assert!(f.contains(&(codes::FIELD_DIFFERS, "examples[main::log].exempt".into())), "{f:?}");
        assert!(f.contains(&(codes::FIELD_DIFFERS, "examples[main::get].negative".into())), "{f:?}");
        let mut p = o.clone();
        p.assumptions.push(crate::ofuda::Assumption {
            kind: crate::ofuda::AssumptionKind::Assume,
            id: "main::f#s1".into(),
            span: "src/main.mkt:2:3".into(),
            statement: "false".into(),
        });
        assert_eq!(fields(&compare(&o, &p)), vec![(codes::ENTRY_EXTRA, "assumptions[main::f#s1]".into())]);
    }
}
