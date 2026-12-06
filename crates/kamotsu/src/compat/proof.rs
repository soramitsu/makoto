//! The native base and the definition table always come from the same program.

use crate::native_proof;
use crate::package::Package;
use crate::prove::{Generated, Outcome, SpecFnSite};
use makoto_base::{Diagnostics, Digest};
use makoto_core::{Program, Ty, TypeDef};
use makoto_front::surface;
use serde_json::Value;
use std::collections::BTreeMap;
use ukehi::compat::{self, Context, Role};
use ukehi::{DefinitionBodies, ItemKind, Obligation, OpenReason};

fn subject(s: &surface::Subject) -> compat::Subject {
    use surface::Subject::*;
    match s {
        Function(i) => compat::Subject::Function(*i),
        SpecFunction(i) => compat::Subject::SpecFunction(*i),
        Lemma(i) => compat::Subject::Lemma(*i),
        Type(t) => compat::Subject::Type(t.clone()),
        Example(i) => compat::Subject::Example(*i),
    }
}

pub(super) fn context(
    old: &Package, old_owners: &BTreeMap<String, String>,
    new: &Package, new_owners: &BTreeMap<String, String>,
    delta: &surface::Comparison,
) -> Result<Context, String> {
    let mut requests = Vec::new();
    for e in delta.entries.iter().filter(|e| !e.skipped) {
        let target = e.new.as_ref().ok_or_else(|| format!("missing NEW subject for {:?}", e.key))?;
        requests.push(compat::Request {
            key: e.key.clone(), slot: e.slot.clone(), old: subject(&e.old), new: subject(target),
        });
    }
    compat::build(old.program(), old_owners, new.program(), new_owners, &requests)
}

pub(super) fn refutation(ctx: &Context, id: &str, bindings: &[Value]) -> Result<Context, String> {
    let entry = ctx.entries.iter().find(|e| e.id == id).ok_or("unknown comparison obligation")?;
    if bindings.len() != entry.binders.len() {
        return Err(format!("expected {} bindings, received {}", entry.binders.len(), bindings.len()));
    }
    let mut lengths = BTreeMap::new();
    for (binder, value) in entry.binders.iter().zip(bindings) {
        let mut ty = &binder.ty;
        while let Ty::Refined(id) = ty {
            let TypeDef::Refine(r) = ctx.program.ty(*id) else { return Err("invalid refinement type".into()) };
            ty = &r.base;
        }
        if matches!(ty, Ty::Slice(_) | Ty::Array(..)) {
            let length = value.as_array().ok_or("expected sequence binding")?.len();
            match binder.role {
                Role::Entry(i) => { lengths.insert(i, length); }
                Role::Final(i) if lengths.get(&i) != Some(&length) => return Err("final referent changed length".into()),
                _ => {}
            }
        }
    }
    compat::refutation(ctx, id, bindings)
}

pub(super) fn specification(p: &Program, o: &Obligation) -> bool {
    matches!(o.item_kind, ItemKind::SpecFn | ItemKind::RefinementType)
        || compat::provenance(p, o) == compat::Provenance::Declaration
}

fn reason(diagnostics: Diagnostics) -> String {
    diagnostics.iter().map(|d| format!("{} {}", d.code, d.message)).collect::<Vec<_>>().join("\n")
}

#[derive(Debug)]
pub(super) struct RowFailure {
    pub kind: OpenReason,
    pub detail: String,
}

impl RowFailure {
    pub fn new(kind: OpenReason, detail: impl Into<String>) -> Self {
        Self { kind, detail: detail.into() }
    }
}

/// This path always has supplied bytes. A negative native verdict rejects them;
/// a kernel resource or availability stop leaves their validity undecided.
fn replayed(outcome: Outcome, unconditional: bool) -> Result<(), RowFailure> {
    match outcome {
        Outcome::Accepted { axioms, .. } if axioms.is_empty() && unconditional => Ok(()),
        Outcome::Accepted { .. } => Err(RowFailure::new(OpenReason::Rejected, "proof requires assumptions")),
        Outcome::Open { reason: OpenReason::Inconclusive, diagnostic } =>
            Err(RowFailure::new(OpenReason::Inconclusive, diagnostic.message)),
        Outcome::Open { diagnostic, .. } => Err(RowFailure::new(OpenReason::Rejected, diagnostic.message)),
    }
}

pub(super) struct Phase {
    pub generated: Generated,
    pub base: Digest,
    definitions: DefinitionBodies,
}

impl Phase {
    pub fn new(p: &Program, generated: Generated) -> Result<Self, String> {
        crate::compiler::check_ledger(&generated).map_err(reason)?;
        let definitions = DefinitionBodies::from_program(p).map_err(|d| d.message)?;
        native_proof::check_definitions(&generated, &definitions).map_err(reason)?;
        let base = native_proof::base(&generated, &native_proof::identity().kernel.build);
        Ok(Self { generated, base, definitions })
    }

    pub fn comparison(ctx: &Context) -> Result<Self, String> {
        let p = &ctx.program;
        let bundle = ukehi::emit(p, &ctx.obligations)
            .map_err(|ds| ds.into_iter().map(|d| d.message).collect::<Vec<_>>().join("\n"))?;
        if ctx.entries.iter().map(|e| &e.id).ne(bundle.goal_names.iter().map(|g| &g.id))
            || ctx.obligations.list.iter().map(|o| &o.id).ne(bundle.goal_names.iter().map(|g| &g.id)) {
            return Err("comparison rows differ from emitted goals".into());
        }
        let spec_fns = p.spec_fns.iter().map(|sf| SpecFnSite {
            lean: format!("MakotoPkg.m_{}.sf_{}", sf.name.module, sf.name.name),
            source: sf.name.to_string(), span: sf.span, recursive: sf.recursive,
        }).collect();
        Self::new(p, Generated { obligations: ctx.obligations.clone(), bundle, spec_fns, store: Default::default() })
    }

    pub fn replay(&self, i: usize, bytes: &[u8]) -> Result<(), RowFailure> {
        let ob = self.generated.obligations.list.get(i)
            .ok_or_else(|| RowFailure::new(OpenReason::Rejected, "missing regenerated goal"))?;
        let outcome = native_proof::replay(&self.definitions, &self.generated, self.base, i, bytes);
        replayed(outcome, ob.depends_on.is_empty())
    }

    pub fn produce(&self, i: usize) -> Result<Vec<u8>, String> {
        if std::env::var_os("KAMOTSU_COMPAT_NO_SEARCH").as_deref() == Some(std::ffi::OsStr::new("1")) {
            return Err("native proof search disabled".into());
        }
        if i >= self.generated.obligations.len() { return Err("missing regenerated goal".into()); }
        match native_proof::produce(&self.definitions, &self.generated, self.base, i) {
            Outcome::Accepted { evidence, .. } => {
                self.replay(i, &evidence).map_err(|e| e.detail)?;
                Ok(evidence)
            }
            Outcome::Open { diagnostic, .. } => Err(format!("{}: {}", native_proof::PROFILE, diagnostic.message)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_base::{Diagnostic, Span};

    #[test]
    fn supplied_evidence_retains_kernel_resource_stops() {
        // A supplied object cannot be mistaken for an absent optional row.
        for (native, expected) in [(OpenReason::Inconclusive, OpenReason::Inconclusive),
            (OpenReason::Rejected, OpenReason::Rejected), (OpenReason::NoEvidence, OpenReason::Rejected)] {
            let diagnostic = Diagnostic::error(crate::codes::NATIVE_PROOF, Span::DUMMY, "kernel detail");
            let failure = replayed(Outcome::Open { reason: native, diagnostic }, true).unwrap_err();
            assert_eq!(failure.kind, expected);
            assert_eq!(failure.detail, "kernel detail");
        }
    }
}
