//! Assembling an Ofuda (`kotowari/05-toolchain.md` §6.2) from what was regenerated, in the
//! three groups that verification compares at different steps (`ofuda::Part`): source fields
//! ([`source_ofuda`]), replay fields ([`apply_replay`]), native fields ([`apply_native`]) and
//! the package policy record.
//!
//! `build --release` and `verify` both call these functions on their own regeneration, so a
//! verifier's regenerated certificate is built exactly as the publisher's was.

use crate::native::NativeBuild;
use crate::package::Package;
use crate::prove::{Generated, Outcome};
use makoto_base::Digest;
use makoto_core::{FnId, Intrinsic, ParamMode, Program, Ty, TypeDef};
use ofuda::ofuda::*;
use ofuda::{ObligationClass, ObligationId};
use std::collections::BTreeSet;

/// A placeholder digest for fields not yet established (never written: the writer is only
/// called after every field is filled).
pub const UNSET: Digest = Digest([0; 32]);

fn location(pkg: &Package, span: makoto_base::Span) -> String {
    pkg.location(span).unwrap_or_else(|| "<generated>".to_string())
}

/// The certificate's source part: everything regenerable from the sources and the running
/// toolchain. Statuses are `open` and native and policy fields are placeholders until
/// [`apply_replay`], [`apply_native`] and [`apply_policy`] fill them.
pub fn source_ofuda(pkg: &Package, g: &Generated, toolchain: &Toolchain, base: Digest) -> Result<Ofuda, makoto_base::Diagnostics> {
    source_ofuda_with_core(pkg, g, toolchain, base, None)
}

/// The library release and verifier already serialize their own source-derived Core.
/// Reuse that serialization when computing the receipt's domain-separated Core digest.
pub(crate) fn source_ofuda_with_core(
    pkg: &Package, g: &Generated, toolchain: &Toolchain, base: Digest, canonical_core: Option<&[u8]>,
) -> Result<Ofuda, makoto_base::Diagnostics> {
    let p = pkg.program();
    let mut errs = makoto_base::Diagnostics::new();
    let mut obligations = Vec::new();
    for (o, goal) in g.obligations.list.iter().zip(&g.bundle.goal_names) {
        let id = match ObligationId::parse(&o.id) {
            Ok(id) => id,
            Err(why) => {
                errs.error(crate::codes::INTERNAL_MISMATCH, o.span, format!("Ukehi produced the obligation id `{}`, which the Ofuda schema rejects: {why}", o.id));
                continue;
            }
        };
        obligations.push(ObligationRecord {
            class: id.class(),
            id,
            span: location(pkg, o.span),
            goal: goal.digest,
            status: Status::Open,
            evidence: None,
            axioms: BTreeSet::new(),
            depends_on: o.depends_on.iter().cloned().collect(),
        });
    }
    if errs.has_errors() {
        return Err(errs);
    }
    let summary = Summary::of(&obligations);
    let assumptions = g
        .obligations
        .ledger
        .iter()
        .map(|e| Assumption {
            kind: match e.kind {
                ukehi::LedgerKind::Axiom => AssumptionKind::Axiom,
                ukehi::LedgerKind::Assume => AssumptionKind::Assume,
            },
            id: e.id.clone(),
            span: location(pkg, e.span),
            statement: e.statement.clone(),
        })
        .collect();
    let library = pkg.manifest.library.is_some();
    let mut environment: BTreeSet<_> = EnvAssumption::BINARY_DEFAULTS.into_iter()
        .filter(|e| !library || *e != EnvAssumption::Cc).collect();
    // The optional Core record is added by the front end only when lowering an input call.
    if p.fns.iter().any(|f| f.intrinsic == Some(Intrinsic::ReadByte)) {
        environment.insert(EnvAssumption::Input);
    }
    if crate::native::uses_scratch(p) {
        environment.insert(EnvAssumption::Workspace);
    }
    let core = match canonical_core {
        Some(bytes) => makoto_base::digest(makoto_base::DigestKind::Core, bytes),
        None => p.digest().map_err(|e| crate::prove::one(crate::codes::INTERNAL_MISMATCH, format!("Core is not canonical JSON: {e}")))?,
    };
    let mode = source_mode(pkg).map_err(|e| crate::prove::one(crate::codes::SOURCE, e))?;
    Ok(Ofuda {
        edition: ofuda::EDITION.to_string(),
        stage: ofuda::TOOLCHAIN_STAGE,
        package: PackageInfo { name: pkg.manifest.name.clone(), version: pkg.manifest.version.clone(), kind: if library { PackageKind::Lib } else { PackageKind::Bin } },
        entry_points: p.entry.filter(|_| !library).map(|e| vec![p.func(e).name.to_string()]).unwrap_or_default(),
        toolchain: toolchain.clone(),
        sources: Sources { mode, tree: pkg.inventory.tree, files: pkg.inventory.files.clone() },
        interfaces: pkg.interfaces.clone(),
        core,
        definitions: g.bundle.definitions_digest,
        base,
        capabilities: pkg.capabilities(),
        obligations,
        summary,
        assumptions,
        examples: examples(pkg, g),
        environment,
        codegen: Codegen {
            native: (!library).then(|| NativeCodegen {
                target: crate::identity::TARGET.to_string(),
                generated_c: UNSET,
                recipe: RecipeRecord { id: String::new(), digest: UNSET },
                tools: Tools {
                    cc: ToolRecord { version: String::new(), digest: UNSET },
                    linker: ToolRecord { version: String::new(), digest: UNSET },
                    sdk: ToolRecord { version: String::new(), digest: UNSET },
                },
            }),
            reproducible: false,
        },
        artifact: ArtifactRecord { name: pkg.manifest.name.clone(), size: 0, digest: UNSET },
        package_policy: PolicyRecord { digest: pkg.policy().digest(), verdict: PolicyOutcome::Fail },
    })
}

/// The source mode of a certificate for `pkg` (ch. 05 §6.2), decided by the source lock the
/// package was loaded from: none is version 1, a fully pinned lock version 2, and a format 3
/// lock of an editable root version 3. Each bound lock is named by its canonical digest.
fn source_mode(pkg: &Package) -> Result<SourceMode, String> {
    let Some(lock) = &pkg.source_lock else { return Ok(SourceMode::Editable) };
    let digest = lock.digest()?;
    Ok(if lock.is_editable() { SourceMode::EditableRegistry(digest) } else { SourceMode::Pinned(digest) })
}

/// The example records (ch. 02 §10.2): one per public, non-test executable function of the
/// package, ascending by function, with the goals of each example and the exemption of a
/// function whose outcome carrier is statically a singleton.
pub fn examples(pkg: &Package, g: &Generated) -> Vec<ExampleRecord> {
    let p = pkg.program();
    let mut out = Vec::new();
    for (i, f) in p.fns.iter().enumerate() {
        if f.intrinsic.is_some() || !f.public || f.test {
            continue;
        }
        let id = FnId(i as u32);
        let uses = |positive: bool| -> Vec<ExampleUse> {
            pkg.front
                .examples
                .iter()
                .filter(|e| e.callee == id && e.positive == positive)
                .map(|e| {
                    let name = e.example.to_string();
                    let goals = g
                        .obligations
                        .list
                        .iter()
                        .filter(|o| o.item == name && o.class == ukehi::Class::Example)
                        .filter_map(|o| ObligationId::parse(&o.id).ok())
                        .filter(|id| id.class() == ObligationClass::Example)
                        .collect();
                    ExampleUse { example: name, goals }
                })
                .collect()
        };
        let positive = uses(true);
        let negative = uses(false);
        let exempt = (singleton_outcome(p, id) && negative.is_empty()).then_some(Exemption::SingletonOutcome);
        out.push(ExampleRecord { function: f.name.to_string(), positive, negative, exempt });
    }
    out.sort_by(|a, b| a.function.cmp(&b.function));
    out
}

/// Whether the outcome carrier of `f` is statically a singleton (ch. 02 §10.2): its result
/// type is a singleton and every `&mut` parameter's referent type is too.
pub fn singleton_outcome(p: &Program, f: FnId) -> bool {
    let func = p.func(f);
    singleton(p, &func.ret)
        && func.params.iter().filter(|x| x.mode == ParamMode::RefMut).all(|x| singleton(p, &func.locals[x.local.index()].ty))
}

fn singleton(p: &Program, t: &Ty) -> bool {
    match t {
        Ty::Unit => true,
        Ty::Array(_, 0) => true,
        Ty::Struct(id) => match p.ty(*id) {
            TypeDef::Struct(s) => s.fields.iter().all(|fd| singleton(p, &fd.ty)),
            _ => false,
        },
        Ty::Enum(id) => matches!(p.ty(*id), TypeDef::Enum(e) if e.variants.len() == 1),
        _ => false,
    }
}

/// Fill the replay part from the outcomes (one per obligation, in order): statuses, selected
/// evidence, audited axioms, and the summary.
pub fn apply_replay(o: &mut Ofuda, g: &Generated, outcomes: &[Option<Outcome>]) {
    for ((rec, ob), outcome) in o.obligations.iter_mut().zip(&g.obligations.list).zip(outcomes) {
        rec.status = crate::prove::status(ob, outcome.as_ref());
        match outcome {
            Some(Outcome::Accepted { digest, axioms, .. }) => {
                rec.evidence = Some(*digest);
                rec.axioms = axioms.clone();
            }
            _ => {
                rec.evidence = None;
                rec.axioms = BTreeSet::new();
            }
        }
    }
    o.summary = Summary::of(&o.obligations);
}

/// A source library publishes exactly the portable Core bytes used to regenerate its goals.
pub(crate) fn library_bytes(pkg: &Package) -> Result<Vec<u8>, makoto_base::Diagnostics> {
    pkg.program().to_canonical_json().map(String::into_bytes)
        .map_err(|e| crate::prove::one(crate::codes::INTERNAL_MISMATCH, format!("Core is not canonical JSON: {e}")))
}

/// Bind the artifact bytes to the appropriate rebuild inputs.
pub fn apply_rebuild(o: &mut Ofuda, bytes: &[u8], native: Option<&NativeBuild>, reproduced: bool) {
    o.codegen.native = native.map(|b| NativeCodegen {
        target: b.target.name().to_owned(),
        generated_c: b.generated_c,
        recipe: RecipeRecord { id: b.recipe_id.clone(), digest: b.recipe_digest },
        tools: b.tools.clone(),
    });
    o.codegen.reproducible = reproduced;
    o.artifact.size = bytes.len() as u64;
    o.artifact.digest = makoto_base::digest(makoto_base::DigestKind::Artifact, bytes);
}

/// Apply each dependency's policy to its own linked module closure. The floor separately
/// checks every obligation and the complete assumption ledger. An example authored only
/// by a downstream consumer cannot satisfy a library's own example requirements.
pub fn package_verdict(pkg: &Package, o: &Ofuda, facts: &ofuda::Facts) -> ofuda::Verdict {
    let mut verdict = ofuda::evaluate(&pkg.policy(), o, facts);
    for (name, dep) in &pkg.dependencies {
        let (outside, examples) = scope_specification(&dep.modules, &facts.public_fns_outside_spec_files, &o.examples);
        let mut scope = o.clone();
        scope.capabilities = dep.capabilities.clone();
        scope.examples = examples;
        let scoped_facts = ofuda::Facts {
            public_fns_outside_spec_files: outside,
            rebuild: facts.rebuild,
        };
        for mut reason in ofuda::evaluate(&dep.policy, &scope, &scoped_facts).reasons {
            reason.message = format!("dependency `{name}`: {}", reason.message);
            verdict.reasons.push(reason);
            verdict.pass = false;
        }
    }
    verdict
}

/// Check source specification policy after every regenerated goal passed replay.
pub(crate) fn source_specification_reasons(pkg: &Package, g: &Generated) -> Vec<ofuda::policy::Reason> {
    let proved = g.obligations.list.iter().map(|obligation| obligation.id.as_str()).collect();
    scoped_specification_reasons(pkg, &public_fns_outside_spec_files(pkg), &examples(pkg, g), &proved)
}

pub(crate) fn scoped_specification_reasons(
    pkg: &Package, outside: &BTreeSet<String>, examples: &[ExampleRecord], proved: &BTreeSet<&str>,
) -> Vec<ofuda::policy::Reason> {
    let reasons = ofuda::policy::specification_reasons;
    let mut out = reasons(&pkg.policy(), outside, examples, proved);
    for (name, dep) in &pkg.dependencies {
        let (outside, examples) = scope_specification(&dep.modules, outside, examples);
        out.extend(reasons(&dep.policy, &outside, &examples, proved).into_iter().map(|mut reason| {
            reason.message = format!("dependency `{name}`: {}", reason.message);
            reason
        }));
    }
    out
}

fn scope_specification(
    modules: &BTreeSet<String>,
    outside: &BTreeSet<String>,
    examples: &[ExampleRecord],
) -> (BTreeSet<String>, Vec<ExampleRecord>) {
    let belongs = |qualified: &str| qualified.split_once("::").is_some_and(|(module, _)| modules.contains(module));
    let outside = outside.iter().filter(|f| belongs(f)).cloned().collect();
    let examples = examples.iter().filter(|e| belongs(&e.function)).cloned().map(|mut e| {
        e.positive.retain(|u| belongs(&u.example));
        e.negative.retain(|u| belongs(&u.example));
        e
    }).collect();
    (outside, examples)
}

/// Record the package policy's digest and verdict.
pub fn apply_policy(o: &mut Ofuda, digest: Digest, pass: bool) {
    o.package_policy = PolicyRecord { digest, verdict: if pass { PolicyOutcome::Pass } else { PolicyOutcome::Fail } };
}

/// The facts a policy is evaluated over beside the certificate.
pub fn facts(pkg: &Package, rebuild: ofuda::Rebuild) -> ofuda::Facts {
    ofuda::Facts {
        public_fns_outside_spec_files: public_fns_outside_spec_files(pkg),
        rebuild,
    }
}

pub(crate) fn public_fns_outside_spec_files(pkg: &Package) -> BTreeSet<String> {
    pkg.front.public_without_contract.iter().map(ToString::to_string).collect()
}
