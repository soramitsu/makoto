//! The verifier chooses the required rows from two independent compilations. Only the
//! proposed witness and native evidence bytes come from the certificate.
use super::certificate::{Certificate, Evidence, Record, SCHEMA};
use super::{proof, search, surface};
use crate::native_proof::{self, PackageVersion};
use crate::package::frozen::Frozen;
use crate::proof_profile::Profile;
use crate::prove::{generate_goals, Generated};
use crate::Package;
use makoto_base::{Diagnostics, Digest, SourceMap, Span};
use makoto_front::surface::{Comparison, Key};
use proof::{Phase, RowFailure};
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use ukehi::compat::{Entry, Rule};
use ukehi::OpenReason;

pub(super) fn diagnostics(ds: Diagnostics) -> String {
    ds.iter().map(|d| format!("[{}] {}", d.code, d.message)).collect::<Vec<_>>().join("\n")
}

fn item(k: &Key) -> String {
    if k.1.is_empty() { format!("{}/{}", k.0, k.2) }
    else if k.2.is_empty() { format!("{}/{}", k.0, k.1) }
    else { format!("{}/{}::{}", k.0, k.1, k.2) }
}

fn rule(r: Rule) -> &'static str {
    match r {
        Rule::Precondition => "precondition",
        Rule::Outcome => "outcome",
        Rule::EnsuresEquivalence => "ensures_equivalence",
        Rule::SpecDomain => "spec_domain",
        Rule::SpecEquality => "spec_equality",
        Rule::SpecResult => "spec_result",
        Rule::TypeCorrespondence => "type_correspondence",
        Rule::SealedExample => "sealed_example",
        Rule::Definedness => "definedness",
        Rule::Refutation => "refutation",
    }
}

#[derive(Debug, Serialize)]
pub(super) struct Open {
    pub item: String,
    pub rule: String,
    pub goal: Option<String>,
    pub reason: String,
    #[serde(skip)]
    source: Option<(bool, Span)>,
    #[serde(skip)]
    inconclusive: bool,
}

impl Open {
    pub(super) fn at(item: &str, rule: &str, goal: Option<&str>, reason: impl Into<String>) -> Self {
        Self { item: item.into(), rule: rule.into(), goal: goal.map(str::to_owned), reason: reason.into(), source: None, inconclusive: false }
    }

    fn row(item: &str, rule: &str, goal: &str, failure: RowFailure) -> Self {
        let mut open = Self::at(item, rule, Some(goal), failure.detail);
        open.inconclusive = failure.kind == OpenReason::Inconclusive;
        open
    }

    pub fn package(p: &Package, reason: String) -> Vec<Self> {
        vec![Self::at(p.name(), "qualification", None, reason)]
    }
}

type Decision = Result<Certificate, Vec<Open>>;

#[derive(Debug)]
pub(super) enum VerifyError {
    Rejected(String),
    Inconclusive(Vec<Open>),
}

impl VerifyError {
    fn from_open(open: Vec<Open>) -> Self {
        if !open.is_empty() && open.iter().all(|o| o.inconclusive) {
            Self::Inconclusive(open)
        } else {
            Self::Rejected(open.into_iter().map(|o| format!("{}: {}",
                o.goal.as_deref().unwrap_or(&o.item), o.reason)).collect::<Vec<_>>().join("\n"))
        }
    }
}

pub(super) struct Pair<'a> {
    pub old: &'a Frozen,
    pub new: &'a Frozen,
    pub(super) a: Package,
    pub(super) b: Package,
    pub(super) delta: Comparison,
    ordinary: Generated,
    pub baseline: Digest,
}

impl<'a> Pair<'a> {
    pub fn new(old: &'a Frozen, new: &'a Frozen, a: Package, b: Package) -> Result<Self, String> {
        if old.closure.root != new.closure.root { return Err("different package names".into()); }
        if a.rules() != b.rules()
            || Profile::closed_tests(&a.snapshot, &a.manifest) != Profile::closed_tests(&b.snapshot, &b.manifest)
        {
            return Err("comparison across different Ukehi rule versions is not established".into());
        }
        let delta = surface::compare(old, &a, new, &b)?;
        let ordinary = generate_goals(&a).map_err(diagnostics)?;
        let base = native_proof::base(&ordinary, &native_proof::identity_of(PackageVersion::of(&ordinary)).kernel.build);
        let baseline = surface::baseline(old, &a, base);
        Ok(Self { old, new, a, b, delta, ordinary, baseline })
    }

    pub fn added(&self) -> &[(String, String)] { &self.delta.added_modules }

    pub fn location(&self, name: &str, open: Option<&Open>) -> (&SourceMap, Span) {
        if let Some((new, span)) = open.and_then(|o| o.source) {
            return (if new { &self.b.map } else { &self.a.map }, span);
        }
        let p = self.a.program();
        let span = name.split_once('/').and_then(|(_, q)| q.split_once("::")).and_then(|(m, n)| {
            let q = makoto_core::QName::new(m, n);
            p.fns.iter().find(|d| d.name == q).map(|d| d.span)
                .or_else(|| p.spec_fns.iter().find(|d| d.name == q).map(|d| d.span))
                .or_else(|| p.examples.iter().find(|d| d.name == q).map(|d| d.span))
                .or_else(|| p.lemmas.iter().find(|d| d.name == q).map(|d| d.span))
                .or_else(|| p.consts.iter().find(|d| d.name == q).map(|d| d.span))
                .or_else(|| p.types.iter().find(|d| d.name() == &q).map(|d| match d {
                    makoto_core::TypeDef::Struct(s) => s.span,
                    makoto_core::TypeDef::Enum(e) => e.span,
                    makoto_core::TypeDef::Refine(r) => r.span,
                }))
        });
        (&self.a.map, span.unwrap_or(Span::DUMMY))
    }

    fn record(&self) -> Record {
        Record {
            schema: SCHEMA.into(), checker: "kamotsu-r15/1".into(),
            from: json!(self.old.closure), to: json!(self.new.closure),
            baseline: self.baseline, toolchain: native_proof::identity_of(PackageVersion::of(&self.ordinary)).to_json(),
            verdict: "compatible".into(), added_modules: self.delta.added_modules.clone(),
            narrowed: BTreeSet::new(), bases: BTreeMap::new(), goals: vec![], finding: Value::Null,
        }
    }

    pub fn issue(&self) -> Decision { self.evaluate(&Input::Produce) }

    pub fn verify(&self, supplied: &Certificate) -> Result<(), VerifyError> {
        let input = Input::replay(supplied).map_err(VerifyError::Rejected)?;
        let expected = self.evaluate(&input).map_err(VerifyError::from_open)?;
        if expected.record != supplied.record || expected.objects != supplied.objects {
            return Err(VerifyError::Rejected("certificate differs from the regenerated claim, bases, or ordered evidence coverage".into()));
        }
        Ok(())
    }

    fn evaluate(&self, input: &Input<'_>) -> Decision {
        let mut record = self.record();
        if let Some(first) = self.delta.breaks.first() {
            record.verdict = "incompatible".into();
            record.finding = json!({"item":item(&first.key),"rule":first.rule,"old":first.old,"new":first.new});
            return Ok(Certificate { record, objects: BTreeMap::new() });
        }

        let version = PackageVersion::of(&self.ordinary);
        let old_fail = |r| Open::package(&self.a, format!("OLD under {}: {r}", version.profile()));
        let new_fail = |r| Open::package(&self.b, format!("NEW under {}: {r}", version.profile()));
        let old = Phase::new(self.a.program(), self.ordinary.clone()).map_err(old_fail)?;
        let new = Phase::new(self.b.program(), generate_goals(&self.b).map_err(|ds| new_fail(diagnostics(ds)))?)
            .map_err(new_fail)?;
        let kernel = native_proof::identity_of(version).kernel.build;
        let mut evidence = Evidence::default();
        let all_old = ordinary_rows(input, "old", &old, |_| true)?;
        let old_proved = append_rows(&mut evidence, "old", &old, all_old);
        let old_spec = surface::qualify(self.old, &self.a, &old.generated, kernel, &old_proved, None).map_err(old_fail)?;
        record.bases.insert("old".into(), old.base);
        record.bases.insert("new".into(), new.base);

        let required = |i: usize| proof::specification(self.b.program(), &new.generated.obligations.list[i]);
        let mut new_rows = ordinary_rows(input, "new", &new, required)?;
        let ctx = proof::context(&self.a, &surface::owners(self.old), &self.b, &surface::owners(self.new), &self.delta)
            .map_err(|r| vec![Open::at(self.a.name(), "comparison", None, r)])?;

        let cmp = Phase::comparison(&ctx).map_err(|r| vec![Open::at(self.a.name(), "comparison", None, r)])?;

        // A red replay never tries the universal producer, enumerates candidates, or
        // requires a caller's executable proof from NEW. The closed antecedent itself
        // proves all prerequisites of the particular public failure.
        if let Some(finding) = input.proposed_break() {
            let id = finding["goal"].as_str().ok_or_else(|| new_fail("missing refuted goal".into()))?;
            let entry = ctx.entries.iter().find(|e| e.id == id && e.rule.is_public_preservation())
                .ok_or_else(|| new_fail("unknown public preservation goal".into()))?;
            let bindings = finding["bindings"].as_array().ok_or_else(|| new_fail("missing witness tuple".into()))?;
            let closed = proof::refutation(&ctx, id, bindings).map_err(new_fail)?;
            let p = Phase::comparison(&closed).map_err(new_fail)?;
            let bytes = input.row("refutation", &p, 0)
                .map_err(|e| vec![Open::row(&item(&entry.key), "refutation", id, e)])?;
            append_rows(&mut evidence, "new", &new, new_rows);
            return Ok(semantic_red(record, evidence, entry, bindings, &p, bytes));
        }

        let mut open: Vec<_> = self.delta.unknown.iter().map(|u| Open::at(&item(&u.finding.key),
            &u.finding.rule, None, &u.reason)).collect();
        open.extend(ctx.unknown.iter().map(|(k,r)| Open::at(&item(k), "comparison", None, r)));
        let mut compared = Vec::new();
        let mut incomplete_equivalences = BTreeSet::new();
        for (i, entry) in ctx.entries.iter().enumerate() {
            match input.row("comparison", &cmp, i) {
                Ok(bytes) => compared.push(Some(bytes)),
                Err(e) if entry.rule == Rule::EnsuresEquivalence && e.kind == OpenReason::NoEvidence => {
                    incomplete_equivalences.insert(&entry.key);
                    let name = makoto_core::QName::new(&entry.key.1, &entry.key.2);
                    if self.a.front.surface.declarations.get(&name).is_some_and(|d| d.public) {
                        record.narrowed.insert(item(&entry.key));
                    }
                    compared.push(None);
                }
                Err(mut error) => {
                    if matches!(input, Input::Produce) && entry.rule.is_public_preservation() {
                        if let Some((bindings, p, bytes)) = search::find(&ctx, i, &self.a, &self.b) {
                            append_rows(&mut evidence, "new", &new, new_rows);
                            return Ok(semantic_red(record, evidence, entry, &bindings, &p, bytes));
                        }
                        error.detail.push_str(". Bounded search found no replayed counterexample.");
                    }
                    open.push(Open::row(&item(&entry.key), rule(entry.rule), &entry.id, error));
                    compared.push(None);
                }
            }
        }
        if !open.is_empty() { return Err(open); }

        let remaining = ordinary_rows(input, "new", &new, |i| !required(i))?;
        for (dst, src) in new_rows.iter_mut().zip(remaining) {
            if src.is_some() { *dst = src; }
        }
        let new_proved = append_rows(&mut evidence, "new", &new, new_rows);
        let new_spec = surface::qualify(self.new, &self.b, &new.generated, kernel, &new_proved, Some(&self.a)).map_err(new_fail)?;
        surface::counts(&old_spec, &new_spec).map_err(|(function, reason)|
            vec![Open::at(&function, "specification", None, reason)])?;
        // An equivalence can have several definedness goals and a final biconditional.
        // It is one optional claim: include the entire group or name the function in narrowed.
        for (i, entry) in ctx.entries.iter().enumerate() {
            if entry.rule == Rule::EnsuresEquivalence && incomplete_equivalences.contains(&entry.key) {
                compared[i] = None;
            }
        }
        record.bases.insert("comparison".into(), cmp.base);
        append_rows(&mut evidence, "comparison", &cmp, compared);
        record.goals = evidence.rows;
        Ok(Certificate { record, objects: evidence.objects })
    }
}

fn semantic_red(mut record: Record, mut evidence: Evidence, entry: &Entry, bindings: &[Value],
                phase: &Phase, bytes: Vec<u8>) -> Certificate {
    record.verdict = "incompatible".into();
    record.finding = json!({"item":item(&entry.key),"rule":rule(entry.rule),"goal":entry.id,"bindings":bindings});
    record.narrowed.clear();
    record.bases.insert("refutation".into(), phase.base);
    evidence.append("refutation", phase, 0, bytes);
    record.goals = evidence.rows;
    Certificate { record, objects: evidence.objects }
}

type Objects = Vec<Option<Vec<u8>>>;

fn ordinary_rows(input: &Input<'_>, name: &str, phase: &Phase, selected: impl Fn(usize)->bool)
    -> Result<Objects, Vec<Open>> {
    let mut open = Vec::new();
    let mut rows = Vec::new();
    for (i, ob) in phase.generated.obligations.list.iter().enumerate() {
        let mut bytes = None;
        if selected(i) {
            match input.row(name, phase, i) {
                Ok(data) => bytes = Some(data),
                Err(mut e) => {
                    e.detail = format!("{name} failed qualification under {}: {}", PackageVersion::of(&phase.generated).profile(), e.detail);
                    let mut failure = Open::row(&ob.item, "qualification", &ob.id, e);
                    failure.source = Some((name == "new", ob.span));
                    open.push(failure);
                }
            }
        }
        rows.push(bytes);
    }
    if open.is_empty() { Ok(rows) } else { Err(open) }
}

fn append_rows(output: &mut Evidence, name: &str, phase: &Phase, rows: Objects) -> BTreeSet<String> {
    let mut proved = BTreeSet::new();
    for (i, row) in rows.into_iter().enumerate() {
        if let Some(bytes) = row {
            proved.insert(phase.generated.bundle.goal_names[i].id.clone());
            output.append(name, phase, i, bytes);
        }
    }
    proved
}

enum Input<'a> {
    Produce,
    Replay { certificate: &'a Certificate, index: BTreeMap<(&'a str, &'a str), Digest> },
}

impl<'a> Input<'a> {
    fn replay(certificate: &'a Certificate) -> Result<Self, String> {
        let mut index = BTreeMap::new();
        for (phase, id, _, evidence) in &certificate.record.goals {
            if index.insert((phase.as_str(), id.as_str()), *evidence).is_some() {
                return Err(format!("duplicate {phase} row {id}"));
            }
        }
        Ok(Self::Replay { certificate, index })
    }

    fn proposed_break(&self) -> Option<&Value> {
        match self {
            Self::Replay { certificate, .. } if !certificate.record.finding.is_null() => Some(&certificate.record.finding),
            _ => None,
        }
    }

    fn row(&self, name: &str, phase: &Phase, i: usize) -> Result<Vec<u8>, RowFailure> {
        let goal = &phase.generated.bundle.goal_names[i];
        match self {
            Self::Produce => phase.produce(i).map_err(|s| RowFailure::new(OpenReason::NoEvidence, s)),
            Self::Replay { certificate, index } => {
                let object = index.get(&(name, goal.id.as_str()))
                    .ok_or_else(|| RowFailure::new(OpenReason::NoEvidence, format!("missing {name} row {}", goal.id)))?;
                let bytes = certificate.objects.get(object)
                    .ok_or_else(|| RowFailure::new(OpenReason::Rejected, "missing evidence object"))?;
                phase.replay(i, bytes)?;
                Ok(bytes.clone())
            }
        }
    }
}
