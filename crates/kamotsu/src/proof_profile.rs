//! Select a locally implemented replay profile. Each certificate identifies the exact
//! kernel, while goal selection, source regeneration and release policy stay shared.
use crate::commands::prove::snapshot_lock;
use crate::native_proof;
use crate::witness_cache::{self, WitnessRun};
use crate::package::Package;
use crate::prove::{self, BaseDir, Generated, Outcome, Plan, ProveOptions};
use makoto_base::{Diagnostics, Digest};
use ofuda::ofuda::Toolchain;
use std::path::Path;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Profile {
    Lean,
    Linear,
}

impl Profile {
    pub(crate) fn for_package(pkg: &Package, requested: Option<Self>) -> Self {
        requested.unwrap_or_else(|| Self::from_inputs(&pkg.snapshot, &pkg.manifest).0)
    }

    /// The producer profile and the input that selected it, without loading a proof tool.
    pub(crate) fn from_inputs(snapshot: &ofuda::Snapshot, manifest: &ofuda::Manifest) -> (Self, &'static str) {
        if let Some(profile) = snapshot_lock(snapshot)
            .and_then(Result::ok)
            .and_then(|lock| Self::requested(&lock.toolchain.saniwa_profile))
        {
            return (profile, "Kamotsu.lock");
        }
        match manifest.proof_profile.as_deref().and_then(Self::requested) {
            Some(profile) => (profile, "Kamotsu.toml"),
            None => (Self::Linear, "default"),
        }
    }

    /// New assertion semantics require explicit opt-in by the root. In
    /// particular a dependency, advisory cache or presented Ofuda cannot
    /// select them. An older recognized lock keeps its modular goals.
    pub(crate) fn closed_tests(snapshot: &ofuda::Snapshot, manifest: &ofuda::Manifest) -> bool {
        if manifest.proof_profile.as_deref() != Some(native_proof::PROFILE_5) || !manifest.language.is_02() {
            return false;
        }
        snapshot_lock(snapshot)
            .and_then(Result::ok)
            .map(|lock| lock.toolchain.saniwa_profile)
            .filter(|name| Self::requested(name).is_some())
            .is_none_or(|name| name == native_proof::PROFILE_5)
    }

    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::Lean => saniwa::evidence::PROFILE,
            Self::Linear => native_proof::PROFILE,
        }
    }

    /// A legacy native preference selects the current native producer.
    fn requested(name: &str) -> Option<Self> {
        match name {
            "makoto-linear/1" | "makoto-linear/2" => Some(Self::Linear),
            _ => Self::named(name),
        }
    }

    /// Resolve the exact replay profile named by an Ofuda. Both native versions resolve to
    /// the embedded checker; which one a package's goals use follows their Ukehi rules
    /// ([`native_proof::Version::of`]), and verification compares the regenerated identity.
    pub(crate) fn named(name: &str) -> Option<Self> {
        match name {
            native_proof::PROFILE | native_proof::PROFILE_4 | native_proof::PROFILE_5 => Some(Self::Linear),
            saniwa::evidence::PROFILE => Some(Self::Lean),
            _ => None,
        }
    }

    /// The exact replay profile this selection uses for a goal list: `makoto-linear/4`
    /// for goals generated under Ukehi rules version 2 (A3 §5).
    pub(crate) fn name_for(self, g: &Generated) -> &'static str {
        match self {
            Self::Lean => saniwa::evidence::PROFILE,
            Self::Linear => native_proof::PackageVersion::of(g).profile(),
        }
    }

    /// Source inventory is independent of how the selected profile produces evidence.
    pub(crate) fn generate(self, pkg: &Package) -> Result<Generated, Diagnostics> {
        match self {
            Self::Lean => prove::generate(pkg),
            Self::Linear => prove::generate_goals(pkg),
        }
    }

    /// Verification follows the presented certificate independently of any
    /// producer preference in the local lock. Only the source root may opt in.
    pub(crate) fn regenerate(self, pkg: &Package, name: &str) -> Result<Generated, Diagnostics> {
        if self == Self::Lean {
            return prove::generate(pkg);
        }
        let mut g = prove::generate_modular_goals(pkg)?;
        if name == native_proof::PROFILE_5 {
            if pkg.manifest.proof_profile.as_deref() != Some(native_proof::PROFILE_5) {
                return Err(prove::one(crate::codes::NATIVE_PROOF, "closed tests require explicit root profile makoto-linear/5"));
            }
            native_proof::ClosedTests::bind(&mut g, pkg.program())?;
        }
        Ok(g)
    }

    /// The toolchain identity for a goal list. The native identity follows the goals'
    /// Ukehi rules: `makoto-linear/3` for rules version 1, `makoto-linear/4` for 2.
    pub(crate) fn identity(self, g: &Generated) -> Result<Toolchain, Diagnostics> {
        match self {
            Self::Lean => crate::identity::locate().map(|id| id.record),
            Self::Linear => Ok(native_proof::identity_of(native_proof::PackageVersion::of(g))),
        }
    }

    pub(crate) fn base_digest(self, g: &Generated, kernel: &Digest) -> Digest {
        match self {
            Self::Lean => g.base_digest(kernel),
            Self::Linear => native_proof::base(g, kernel),
        }
    }

    pub(crate) fn plans(self, pkg: &Package, g: &Generated) -> Vec<Plan> {
        match self {
            Self::Lean => prove::plan(pkg, g),
            Self::Linear => g
                .obligations
                .list
                .iter()
                .map(|o| Plan {
                    id: o.id.clone(),
                    script: String::new(),
                    file: None,
                    stale: None,
                    proof: ofuda::ProofRef::Portfolio(native_proof::PackageVersion::of(g).portfolio().into()),
                })
                .collect(),
        }
    }

    pub(crate) fn prepare(
        self,
        dir: &Path,
        g: &Generated,
        kernel: &Digest,
        cached: bool,
        program: &makoto_core::Program,
    ) -> Result<ReplayBase, Diagnostics> {
        match self {
            Self::Lean => {
                let build = if cached {
                    prove::build_proof_base
                } else {
                    prove::build_base
                };
                build(dir, g, kernel).map(|b| ReplayBase::Lean(Box::new(b)))
            }
            Self::Linear => {
                let definitions = ukehi::DefinitionBodies::from_program(program).map_err(|d| {
                    let mut errors = Diagnostics::new();
                    errors.push(d);
                    errors
                })?;
                native_proof::check_definitions(g, &definitions)?;
                Ok(ReplayBase::Linear(
                    native_proof::base(g, kernel),
                    definitions,
                ))
            }
        }
    }
}

pub(crate) enum ReplayBase {
    Lean(Box<BaseDir>),
    Linear(Digest, ukehi::DefinitionBodies),
}

impl ReplayBase {
    /// Withdraw what later runs could trust of this base, and say whether anything was
    /// held. A Lean receipt, named by the base's contents, authorizes reuse of a copy of
    /// its compiled modules; the embedded checker keeps nothing.
    pub(crate) fn revoke(&self) -> Result<bool, Diagnostics> {
        match self {
            Self::Lean(base) => base.revoke(),
            Self::Linear(..) => Ok(false),
        }
    }

    pub(crate) fn digest(&self) -> Digest {
        match self {
            Self::Lean(b) => b.digest(),
            Self::Linear(d, _) => *d,
        }
    }

    pub(crate) fn attempt(
        &self,
        g: &Generated,
        plans: &[Plan],
        selected: &(dyn Fn(&Plan) -> bool + Sync),
        options: &ProveOptions,
        progress: &(dyn Fn(&Plan, &Outcome) + Sync),
    ) -> (Vec<Option<Outcome>>, Option<WitnessRun>) {
        match self {
            Self::Lean(b) => (prove::attempt_all(b, plans, selected, options, progress), None),
            Self::Linear(digest, definitions) => {
                let directory = options.cache.as_deref().map(witness_cache::directory);
                let keys = witness_cache::Keys::new(crate::identity::build_digest(), g);
                let results = prove::parallel(plans.len(), options.jobs, &|i| selected(&plans[i]), &|i| {
                    let (outcome, usage) = witness_cache::attempt(directory.as_deref(), keys.for_goal(i), definitions, g, *digest, i);
                    progress(&plans[i], &outcome);
                    (outcome, usage)
                });
                let mut run = WitnessRun { directory, goals: Default::default(), profile: native_proof::PackageVersion::of(g).profile().into() };
                let outcomes = results.into_iter().zip(plans).map(|(result, plan)| {
                    result.map(|(outcome, usage)| {
                        run.goals.insert(plan.id.clone(), usage);
                        outcome
                    })
                }).collect();
                run.trim_after_writes();
                (outcomes, Some(run))
            }
        }
    }

    pub(crate) fn replay(
        &self,
        g: &Generated,
        objects: &[Option<Vec<u8>>],
        jobs: usize,
    ) -> Vec<Option<Outcome>> {
        match self {
            Self::Lean(b) => prove::replay_all(b, &g.goal_ids(), objects, jobs),
            Self::Linear(d, definitions) => {
                prove::parallel(g.obligations.len(), jobs, &|i| objects[i].is_some(), &|i| {
                    native_proof::replay_evidence(
                        definitions,
                        g,
                        *d,
                        i,
                        objects[i].as_deref().unwrap_or_default(),
                    )
                })
            }
        }
    }
}
