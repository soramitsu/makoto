//! Attempt the obligations of the generated items with the package's own
//! native proof profile, exactly as `kamotsu prove` does.
use super::super::{Ctx, FAILURE};
use crate::package::Package;
use crate::proof_profile::Profile;
use crate::prove::{Outcome, Plan, ProveOptions};
use makoto_core::{FnId, QName};
use std::collections::BTreeSet;

#[derive(Clone, Debug, Default)]
pub(super) struct Proof {
    /// The profile whose checker accepted the evidence, if it ran.
    pub profile: Option<&'static str>,
    pub obligations: usize,
    pub proved: usize,
    pub open: Vec<String>,
    /// The checker's reason for the first open goal.
    pub cause: Option<String>,
    pub assumptions: usize,
}

impl Proof {
    pub fn complete(&self) -> bool {
        self.profile.is_some() && self.open.is_empty() && self.obligations != 0
    }
}

pub(super) fn attempt(ctx: &Ctx, pkg: &Package, functions: &[QName]) -> Result<Proof, i32> {
    let profile = Profile::for_package(pkg, None);
    let report = |d| {
        ctx.diags(&d, &pkg.map);
        FAILURE
    };
    let g = profile.generate(pkg).map_err(report)?;
    let p = pkg.program();
    let mut items: Vec<String> = functions.iter().map(ToString::to_string).collect();
    let callee = |id: FnId| functions.contains(&p.func(id).name);
    let examples = p.examples.iter().filter(|e| callee(e.callee));
    items.extend(examples.map(|e| e.name.to_string()));
    let mine: BTreeSet<&str> = g
        .obligations
        .list
        .iter()
        .filter(|o| items.contains(&o.item))
        .map(|o| o.id.as_str())
        .collect();
    let mut proof = Proof {
        obligations: mine.len(),
        assumptions: g.obligations.ledger.len(),
        ..Proof::default()
    };
    if profile != Profile::Linear {
        // Lean needs a separate toolchain. Leave its goals to `kamotsu prove`.
        proof.open = mine.into_iter().map(str::to_owned).collect();
        return Ok(proof);
    }
    let identity = profile.identity(&g).map_err(report)?;
    let base = profile
        .prepare(&ctx.target(), &g, &identity.kernel.build, true, p)
        .map_err(report)?;
    let plans = profile.plans(pkg, &g);
    let options = ProveOptions {
        replay_produced: false,
        ..ProveOptions::for_profile(&ctx.root, profile)
    };
    let selected = |plan: &Plan| mine.contains(plan.id.as_str());
    let (outcomes, _) = base.attempt(&g, &plans, &selected, &options, &|_, _| {});
    proof.profile = Some(profile.name_for(&g));
    for (o, outcome) in g.obligations.list.iter().zip(&outcomes) {
        match outcome {
            Some(Outcome::Accepted { .. }) => proof.proved += 1,
            Some(Outcome::Open { diagnostic, .. }) => {
                proof.open.push(o.id.clone());
                proof
                    .cause
                    .get_or_insert_with(|| diagnostic.message.clone());
            }
            None => {}
        }
    }
    Ok(proof)
}

/// The open obligation of each example of `function`, in source order. `None`
/// means that the checker accepts the example. Another profile's examples are
/// left to the full check.
pub(super) fn open_examples(
    ctx: &Ctx,
    pkg: &Package,
    function: &QName,
) -> Result<Vec<Option<String>>, i32> {
    let proof = attempt(ctx, pkg, std::slice::from_ref(function))?;
    let p = pkg.program();
    Ok(p.examples
        .iter()
        .filter(|e| p.func(e.callee).name == *function)
        .map(|e| {
            let own = format!("{}#", e.name);
            let open = proof.open.iter().find(|id| id.starts_with(&own))?;
            proof.profile.is_some().then(|| open.clone())
        })
        .collect())
}
