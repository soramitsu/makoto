//! Makoto's bounded linear-integer proof profile. The verifier regenerates the
//! counterexample branches. Evidence supplies only nonnegative multipliers.
mod abstraction;
mod affine;
#[cfg(test)]
mod audit;
mod cases;
mod closed;
mod closed_test;
pub(crate) use closed_test::ClosedTests;
mod codec;
mod conditionals;
mod congruence;
mod context;
mod derivation;
mod discrete;
mod discrete_ranges;
mod division;
mod finite;
mod frames;
mod function_bounds;
mod instance_report;
mod instances;
mod instantiate;
mod integers;
mod kernel;
mod lifted;
mod linear4;
mod linear_slice;
mod list_equality;
mod lower;
mod lower_prefix;
mod masks;
mod options;
mod packed;
mod polynomial;
mod predicates;
mod prefix_copy;
mod pointwise;
mod prefixes;
mod premises;
mod quantifiers;
mod ranges;
mod reads;
mod records;
mod recursive;
mod rounded;
mod search;
mod sequent;
mod simplex;
mod specialize;
mod stored_cells;
mod sums;
mod truncation;
mod words;

use crate::commands::{write_atomic, Ctx, FAILURE, SUCCESS};
use crate::prove::{self, Generated, Outcome};
use makoto_base::{digest, to_canonical, Diagnostic, Digest, DigestKind, Span};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::BTreeMap;
use std::path::Path;
use ukehi::OpenReason;

pub(crate) const PROFILE: &str = "makoto-linear/3";
pub(crate) const PORTFOLIO: &str = "linear-elimination/3";
/// [0.2] The native profile of Ukehi rules version 2 (A3 §5, D-193).
pub(crate) const PROFILE_4: &str = "makoto-linear/4";
/// Opt-in extension for closed, deterministic test assertions.
pub(crate) const PROFILE_5: &str = "makoto-linear/5";
/// Separate certificate interpretation for exact adjacent slice projections.
/// Only a rules-2 package can request it, always with the prepared flag.
const CONTIGUOUS: &str = "makoto-linear/4-contiguous/1";
/// A read retained through both arms of a conditional slice write, rules 2 only.
const JOINED_READS: &str = "makoto-linear/4-joined-reads/1";
/// A read retained along every path through nested guarded slice writes, rules 2 only.
const BRANCH_READS: &str = "makoto-linear/4-branch-reads/1";
/// Prove strict window bounds for a nonempty vector slice, rules 2 only.
const VECTOR_SLICE: &str = "makoto-linear/4-vector-slice/1";
/// Strict window bounds with a regenerated projected field length, rules 2 only.
const FIELD_SLICE: &str = "makoto-linear/4-field-slice/1";
const FRAME_READS: &str = "makoto-linear/4-frame-reads/1";
const SIGNED_RANGES: &str = "makoto-linear/4-signed-ranges/1";
const OFFSET_FRAMES: &str = "makoto-linear/4-offset-frames/1";
/// Guard-preserving length and constructor-tag projections of premises, rules 2 only.
const GUARDED_PUSH: &str = "makoto-linear/4-guarded-push/1";
const HOST_EQUALITY: &str = "makoto-linear/4-host-equality/1";
const CRYPTO_EQUALITY: &str = "makoto-linear/4-crypto-equality/1";
const RECORD_CASES: &str = "makoto-linear/4-record-cases/1";
const RECORD_SEQUENCES: &str = "makoto-linear/4-record-sequences/1";
const FINITE_CONTRACTS: &str = "makoto-linear/4-finite-contracts/1";
const CONTRACT_MODELS: &str = "makoto-linear/4-contract-models/1";
const SYMBOLIC_MODELS: &str = "makoto-linear/4-symbolic-models/1";
const CLOSED_STORE: &str = "makoto-linear/4-closed-store/1";
const RECORD_PATHS: &str = "makoto-linear/4-record-paths/1";
const STRUCTURAL_WF: &str = "makoto-linear/4-structural-wf/1";
const FOLD_STEP: &str = "makoto-linear/4-fold-step/1";
const MAP_CANCEL: &str = "makoto-linear/4-map-cancel/1";
const MAP_UPDATES: &str = "makoto-linear/4-map-updates/1";
const RECORD_CONCAT: &str = "makoto-linear/4-record-concat/1";
const CONSTRUCTOR_EQUALITY: &str = "makoto-linear/4-constructor-equality/1";
const FINITE_COLLECTIONS: &str = "makoto-linear/4-finite-collections/1";
const GUARDED_DATA: &str = "makoto-linear/4-guarded-data/1";
const CLOSED_CONSTRUCTOR: &str = "makoto-linear/4-closed-constructor/1";
/// Integers of any size, rules 2 only. The only identity that admits `lifted_products`.
const BIG_INTEGERS: &str = "makoto-linear/4-big-integers/1";
/// What the producer tries on a [`BIG_INTEGERS`] goal. The general portfolio has already
/// failed on the same obligation by then. Verification admits every translation.
const BIG_INTEGER_SEARCH: [Translation; 10] = [
    Translation::Direct,
    Translation::Congruence,
    Translation::Contextual,
    Translation::Focused,
    Translation::Polynomial,
    Translation::LiftedProducts,
    Translation::ArithmeticClasses,
    Translation::IntegerRelations,
    Translation::AffineClasses,
    Translation::Abstract,
];
pub(crate) const PORTFOLIO_4: &str = "linear-elimination/4";
pub(crate) const MAX_EVIDENCE_BYTES: usize = 1 << 20;

/// The arithmetic certificate version for the modular goal. It follows the Ukehi rules the
/// goals were generated under, which the package manifest selects: rules version 1 (a
/// `makoto = "0.1.0"` package) keeps `makoto-linear/3` byte for byte, and rules version 2
/// selects `makoto-linear/4` (A3 §5: version 3 is not selectable for rules version 2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Version {
    V3,
    V4,
}

impl Version {
    pub(crate) fn of_rules(rules: ukehi::Rules) -> Self {
        match rules {
            ukehi::Rules::V1 => Self::V3,
            ukehi::Rules::V2 => Self::V4,
        }
    }

    pub(crate) fn of(g: &Generated) -> Self {
        Self::of_rules(g.obligations.rules)
    }

    pub(crate) fn profile(self) -> &'static str {
        match self {
            Self::V3 => PROFILE,
            Self::V4 => PROFILE_4,
        }
    }

    pub(crate) fn portfolio(self) -> &'static str {
        match self {
            Self::V3 => PORTFOLIO,
            Self::V4 => PORTFOLIO_4,
        }
    }

    fn kernel_version(self) -> &'static str {
        match self {
            Self::V3 => "3",
            Self::V4 => "4",
        }
    }

    fn ukehi_rules(self) -> u32 {
        match self {
            Self::V3 => ukehi::RULE_VERSION,
            Self::V4 => ukehi::RULE_VERSION_2,
        }
    }
}

/// The `makoto-linear/3` identity of a 0.1 package.
pub(crate) fn identity() -> ofuda::ofuda::Toolchain {
    identity_of(Version::V3)
}

/// Rules 3 extend the package language of proofs. The modular disjunct
/// continues to use exactly the rules-2 arithmetic certificate reader.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PackageVersion {
    Modular(Version),
    ClosedTests,
}

impl From<Version> for PackageVersion {
    fn from(version: Version) -> Self { Self::Modular(version) }
}

impl PackageVersion {
    pub(crate) fn of(g: &Generated) -> Self {
        if g.closed_tests.is_some() { Self::ClosedTests } else { Version::of(g).into() }
    }

    pub(crate) fn profile(self) -> &'static str {
        match self {
            Self::Modular(v) => v.profile(),
            Self::ClosedTests => PROFILE_5,
        }
    }

    pub(crate) fn portfolio(self) -> &'static str {
        match self {
            Self::Modular(v) => v.portfolio(),
            Self::ClosedTests => "linear-elimination/5",
        }
    }

    fn kernel_version(self) -> &'static str {
        match self {
            Self::Modular(v) => v.kernel_version(),
            Self::ClosedTests => "5",
        }
    }

    fn ukehi_rules(self) -> u32 {
        match self {
            Self::Modular(v) => v.ukehi_rules(),
            Self::ClosedTests => ukehi::CLOSED_TEST_RULE_VERSION,
        }
    }
}

pub(crate) fn identity_of(version: impl Into<PackageVersion>) -> ofuda::ofuda::Toolchain {
    let version = version.into();
    let build = crate::identity::build_digest();
    // The source inventory covers the Makoto kernel, interpreter and host lowering.
    ofuda::ofuda::Toolchain {
        makoto: crate::identity::MAKOTO_VERSION.into(),
        build,
        kernel: ofuda::ofuda::Kernel {
            name: "makoto-linear".into(),
            version: version.kernel_version().into(),
            build,
        },
        prelude: ukehi::prelude_digest(),
        proof_library: digest(DigestKind::ProofLibrary, b"[]"),
        portfolio: version.portfolio().into(),
        ukehi_rules: version.ukehi_rules(),
        saniwa_profile: version.profile().into(),
    }
}

pub(crate) fn base(g: &Generated, kernel: &Digest) -> Digest {
    ukehi::base_digest(
        kernel,
        &[],
        &g.bundle.prelude_digest,
        &g.bundle.definitions_digest,
        &g.bundle.goal_digests(),
    )
}

fn unadmitted<'a>(
    g: &'a Generated,
    definitions: &'a ukehi::DefinitionBodies,
) -> impl Iterator<Item = (&'a str, &'a str)> {
    g.spec_fns
        .iter()
        .filter(|def| def.recursive)
        .filter_map(|def| {
            let reason = match def.source.split_once("::") {
                Some((module, name)) => definitions.recursive_refusal(module, name)?,
                None => "unrecognized qualified name",
            };
            Some((def.source.as_str(), reason))
        })
}

pub(crate) fn check_definitions(
    g: &Generated,
    definitions: &ukehi::DefinitionBodies,
) -> Result<(), makoto_base::Diagnostics> {
    if let Some((name, reason)) = unadmitted(g, definitions).next() {
        return Err(prove::one(
            crate::codes::NATIVE_PROOF,
            format!(
                "{} cannot admit the recursive specification definition `{name}`: {reason}",
                PackageVersion::of(g).profile()
            ),
        ));
    }
    Ok(())
}

/// Each translation is independently sufficient to establish the verifier-selected
/// goal. Evidence chooses a supported derivation, never a goal or a premise.
#[derive(Clone, Copy, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Translation {
    Direct,
    Expanded,
    Contextual,
    Focused,
    Computed,
    Sparse,
    Thin,
    Components,
    Cases,
    Induction,
    Bounds,
    Recursive,
    RecursiveCore,
    Congruence,
    PointwiseStore,
    Relational,
    Polynomial,
    Abstract,
    Frames,
    ReadChain,
    PackedWord,
    FrameObservations,
    GuardedCalculation,
    RejectedCell,
    CallFootprint,
    CheckedCallValue,
    FrameReturn,
    CopyStep,
    Pruned,
    Grounded,
    ConcreteEncodings,
    WordCases,
    CaseComponents,
    IntegerRelations,
    PredicateFacts,
    FunctionBounds,
    BoundedWords,
    Tree,
    Sliced,
    IntegerCuts,
    FocusedCuts,
    Control,
    FiniteRange,
    InvertedCases,
    ContractCases,
    DiscreteCases,
    DiscreteRanges,
    Affine,
    ArithmeticClasses,
    AffineClasses,
    LiftedProducts,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Certificate {
    profile: String,
    base: Digest,
    id: String,
    goal: Digest,
    translation: Translation,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    components: Vec<Translation>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    cuts: Vec<u32>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    steps: Vec<derivation::Step>,
    /// [0.2] `makoto-linear/4` only: the translation applies to the goal after the version 4
    /// preparation of A3 §5 ([`linear4::prepare`]). Absent (false) under version 3, and for a
    /// version 4 goal replayed by the version 3 translation.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    prepared: bool,
    weights: Vec<Vec<u64>>,
}

impl Certificate {
    fn encode(&self) -> Result<Vec<u8>, String> {
        let value = serde_json::to_value(self).map_err(|e| e.to_string())?;
        let bytes = to_canonical(&value)
            .map_err(|e| e.to_string())?
            .into_bytes();
        if bytes.len() > MAX_EVIDENCE_BYTES {
            return Err("native proof exceeds the evidence byte limit".into());
        }
        Ok(bytes)
    }
}

fn open(reason: OpenReason, message: impl Into<String>) -> Outcome {
    Outcome::Open {
        reason,
        diagnostic: Diagnostic::error(crate::codes::NATIVE_PROOF, Span::DUMMY, message.into()),
    }
}

enum ReplayError {
    Rejected(String),
    Inconclusive(String),
}

impl From<String> for ReplayError {
    fn from(message: String) -> Self {
        Self::Rejected(message)
    }
}

impl From<&str> for ReplayError {
    fn from(message: &str) -> Self {
        Self::Rejected(message.to_owned())
    }
}

type Branches = Vec<Vec<Vec<i128>>>;

/// The rules look a variable up by identity. A goal in which one identity stands for two
/// variables at one place would give a fact about the outer one to the inner one.
fn single_scope(goal: &ukehi::Goal) -> Result<(), String> {
    if goal.repeats_identity() {
        return Err("a bound variable repeats the identity of a variable in scope".into());
    }
    Ok(())
}

fn matrices(
    translation: Translation,
    definitions: &ukehi::DefinitionBodies,
    goal: &ukehi::Goal,
) -> Result<(Branches, Option<String>), String> {
    single_scope(goal)?;
    match translation {
        Translation::Direct => lower::lower_with_notes(goal),
        Translation::BoundedWords => function_bounds::words(goal, definitions),
        Translation::FunctionBounds => function_bounds::matrices(goal, definitions),
        Translation::IntegerCuts => rounded::checked(goal, definitions, Translation::Abstract),
        Translation::FocusedCuts => rounded::checked(goal, definitions, Translation::Focused),
        Translation::AffineClasses => congruence::arithmetic::affine_classes(goal, definitions),
        Translation::ArithmeticClasses => congruence::arithmetic::matrices(goal, definitions),
        Translation::Affine => {
            if affine::establish(goal, definitions) {
                Ok((vec![vec![vec![-1]]], None))
            } else {
                Err("affine argument congruence does not entail the claim".into())
            }
        }
        Translation::Sliced => {
            let mut smaller = goal.clone();
            premises::slice(&mut smaller)?;
            if smaller.hyps.len() == goal.hyps.len() {
                return Err("single context component".into());
            }
            let mut expanded = predicates::expose(&smaller, definitions)?;
            definitions.evaluate_context(&mut expanded);
            if expanded.claim == ukehi::term::Term::True || congruence::ordered(&expanded) {
                return Ok((vec![vec![vec![-1]]], None));
            }
            matrices(Translation::Focused, definitions, &expanded)
        }
        Translation::PredicateFacts => {
            let g = predicates::ground(goal, definitions)?;
            if g.claim == ukehi::term::Term::True || congruence::establish(&g) {
                return Ok((vec![vec![vec![-1]]], None));
            }
            matrices(Translation::Focused, definitions, &g)
        }
        Translation::ConcreteEncodings => {
            let mut reduced = goal.clone();
            if !definitions.evaluate_encodings(&mut reduced) {
                return Err("no concrete encoding evidence".into());
            }
            if reduced.claim == ukehi::term::Term::True {
                return Ok((vec![vec![vec![-1]]], None));
            }
            matrices(Translation::Focused, definitions, &reduced)
        }
        Translation::Grounded => {
            let mut reduced = goal.clone();
            if !definitions.evaluate_context(&mut reduced) {
                return Err("no concrete values in the context".into());
            }
            if reduced.claim == ukehi::term::Term::True {
                return Ok((vec![vec![vec![-1]]], None));
            }
            matrices(Translation::Focused, definitions, &reduced)
        }
        Translation::Tree => Err("a derivation tree requires its proof steps".into()),
        Translation::Pruned => Err("prefix derivation requires explicit prefix selections".into()),
        Translation::Abstract => abstraction::matrices(goal, definitions),
        Translation::Frames => frames::matrices(goal, definitions),
        Translation::ReadChain => frames::read_chain::matrices(goal, definitions),
        Translation::PackedWord => frames::packed::matrices(goal, definitions),
        Translation::FrameObservations => frames::observations::matrices(goal, definitions),
        Translation::GuardedCalculation => frames::recurrence::matrices(goal, definitions),
        Translation::RejectedCell => frames::counterexample::matrices(goal, definitions),
        Translation::CallFootprint => frames::transport::matrices(goal, definitions),
        Translation::CheckedCallValue => frames::transport::value::matrices(goal, definitions),
        Translation::FrameReturn => frames::accepted::matrices(goal, definitions),
        Translation::CopyStep => frames::observations::copy(goal, definitions),
        Translation::Polynomial => Ok((polynomial::lower(goal, definitions)?, None)),
        Translation::LiftedProducts => lifted::matrices(goal, definitions),
        Translation::IntegerRelations => {
            if !integers::establish(goal, definitions) {
                return Err("integer relations do not entail the claim".into());
            }
            Ok((vec![vec![vec![-1]]], None))
        }
        Translation::Congruence => {
            if !congruence::establish(goal) {
                return Err("first-order congruence does not entail the claim".into());
            }
            Ok((vec![vec![vec![-1]]], None))
        }
        Translation::PointwiseStore => {
            if !pointwise::establish(goal, definitions) {
                return Err("pointwise store does not establish this prefix".into());
            }
            Ok((vec![vec![vec![-1]]], None))
        }
        Translation::Bounds => {
            if !ranges::establish(goal) {
                return Err("integer bounds do not entail the claim".into());
            }
            Ok((vec![vec![vec![-1]]], None))
        }
        Translation::Relational => {
            let relation = records::relational(goal, definitions)?;
            if congruence::establish(&relation) {
                return Ok((vec![vec![vec![-1]]], None));
            }
            matrices(Translation::Focused, definitions, &relation)
        }
        Translation::Recursive => recursive::matrices(definitions, goal),
        Translation::RecursiveCore => recursive::core(definitions, goal),
        Translation::Components
        | Translation::Cases
        | Translation::Induction
        | Translation::CaseComponents
        | Translation::DiscreteRanges
        | Translation::DiscreteCases
        | Translation::ContractCases
        | Translation::InvertedCases
        | Translation::FiniteRange
        | Translation::Control
        | Translation::WordCases => {
            Err("a component derivation requires its leaf selections".into())
        }
        Translation::Sparse | Translation::Thin => {
            let mut reduced = goal.clone();
            context::simplify(&mut reduced)?;
            let keep = if matches!(translation, Translation::Thin) {
                4
            } else {
                14
            };
            premises::select(&mut reduced, keep, keep)?;
            matrices(Translation::Focused, definitions, &reduced)
        }
        Translation::Computed => {
            let mut reduced = goal.clone();
            definitions.compute(&mut reduced);
            if reduced.claim == ukehi::term::Term::True {
                reduced.hyps.clear();
                return lower::lower_with_notes(&reduced);
            }
            matrices(Translation::Focused, definitions, &reduced)
        }
        Translation::Expanded | Translation::Contextual | Translation::Focused => {
            let focus = |g: &mut ukehi::Goal| {
                if matches!(translation, Translation::Focused) {
                    premises::focus(g)?;
                }
                Ok::<_, String>(())
            };
            let selected;
            let goal = if matches!(translation, Translation::Focused) && goal.hyps.len() > 128 {
                let mut g = goal.clone();
                focus(&mut g)?;
                selected = g;
                &selected
            } else {
                goal
            };
            let mut expanded = definitions.unfold(goal)?;
            if matches!(translation, Translation::Contextual | Translation::Focused) {
                context::ground_list_claim(&mut expanded)?;
                closed::simplify(&mut expanded)?;
                records::normalize(&mut expanded, definitions)?;
            }
            let mut opened = quantifiers::open(&expanded)?;
            if matches!(translation, Translation::Contextual | Translation::Focused) {
                if matches!(translation, Translation::Focused) {
                    context::simplify(&mut opened)?;
                    focus(&mut opened)?;
                }
                instantiate::extend(&mut opened)?;
                context::simplify(&mut opened)?;
                options::simplify(&mut opened)?;
                context::simplify(&mut opened)?;
                closed::simplify(&mut opened)?;
                focus(&mut opened)?;
                let opens_index = matches!(opened.claim, ukehi::term::Term::Forall(..));
                opened = quantifiers::open(&opened)?;
                if opens_index {
                    instantiate::extend(&mut opened)?;
                }
                if ranges::establish(&opened) {
                    return Ok((vec![vec![vec![-1]]], None));
                }
                division::normalize(&mut opened)?;
                context::apply_implications(&mut opened);
                sums::normalize(&mut opened, definitions.guarded_sums())?;
                prefixes::normalize(&mut opened)?;
                list_equality::normalize(&mut opened)?;
                reads::normalize(&mut opened)?;
                packed::normalize(&mut opened)?;
                truncation::normalize(&mut opened)?;
                conditionals::normalize(&mut opened)?;
            }
            division::normalize(&mut opened)?;
            words::normalize(&mut opened)?;
            focus(&mut opened)?;
            lower::lower_with_notes(&opened)
        }
    }
}

fn check(
    definitions: &ukehi::DefinitionBodies,
    g: &Generated,
    base: Digest,
    i: usize,
    bytes: &[u8],
) -> Result<(), ReplayError> {
    if bytes.len() > MAX_EVIDENCE_BYTES {
        return Err("native proof exceeds the evidence byte limit".into());
    }
    let cert: Certificate =
        serde_json::from_slice(bytes).map_err(|e| format!("invalid native evidence: {e}"))?;
    let obligation = &g.obligations.list[i];
    let version = Version::of(g);
    let halves = cert.profile == CONTIGUOUS && version == Version::V4 && cert.prepared;
    let vector_slice = cert.profile == VECTOR_SLICE && version == Version::V4 && cert.prepared;
    let field_slice = cert.profile == FIELD_SLICE && version == Version::V4 && cert.prepared;
    let push = cert.profile == GUARDED_PUSH && version == Version::V4 && cert.prepared;
    let host = cert.profile == HOST_EQUALITY && version == Version::V4 && cert.prepared;
    let crypto = cert.profile == CRYPTO_EQUALITY && version == Version::V4 && cert.prepared;
    let constructor = cert.profile == CLOSED_CONSTRUCTOR && version == Version::V4 && cert.prepared;
    let data = cert.profile == GUARDED_DATA && version == Version::V4 && cert.prepared;
    let records = cert.profile == RECORD_CASES && version == Version::V4 && cert.prepared;
    let finite = cert.profile == FINITE_COLLECTIONS && version == Version::V4 && cert.prepared;
    let equality = cert.profile == CONSTRUCTOR_EQUALITY && version == Version::V4 && cert.prepared;
    let sequences = cert.profile == RECORD_SEQUENCES && version == Version::V4 && cert.prepared;
    let contracts = cert.profile == FINITE_CONTRACTS && version == Version::V4 && cert.prepared;
    let models = cert.profile == CONTRACT_MODELS && version == Version::V4 && cert.prepared;
    let symbolic = cert.profile == SYMBOLIC_MODELS && version == Version::V4 && cert.prepared;
    let closed_store = cert.profile == CLOSED_STORE && version == Version::V4 && cert.prepared;
    let record_paths = cert.profile == RECORD_PATHS && version == Version::V4 && cert.prepared;
    let structural_wf = cert.profile == STRUCTURAL_WF && version == Version::V4 && cert.prepared;
    let fold_step = cert.profile == FOLD_STEP && version == Version::V4 && cert.prepared;
    let map_cancel = cert.profile == MAP_CANCEL && version == Version::V4 && cert.prepared;
    let map_updates = cert.profile == MAP_UPDATES && version == Version::V4 && cert.prepared;
    let record_concat = cert.profile == RECORD_CONCAT && version == Version::V4 && cert.prepared;
    let joined_reads = cert.profile == JOINED_READS && version == Version::V4 && cert.prepared;
    let branch_reads = cert.profile == BRANCH_READS && version == Version::V4 && cert.prepared;
    let frame_reads = cert.profile == FRAME_READS && version == Version::V4 && cert.prepared;
    let big_integers = cert.profile == BIG_INTEGERS && version == Version::V4 && cert.prepared;
    let signed_ranges = cert.profile == SIGNED_RANGES && version == Version::V4 && cert.prepared;
    let offset_frames = cert.profile == OFFSET_FRAMES && version == Version::V4 && cert.prepared;
    // A proof using a contract projection must be decoded and checked
    // under its own identity, even when its weight vector is empty.
    if (!contracts && version == Version::V4 && definitions.contract_cases(&obligation.goal))
        || (!models && version == Version::V4 && definitions.contract_models(&obligation.goal))
        || (!halves && !push && !host && !crypto && !constructor && !data && !records && !finite && !equality && !sequences && !contracts && !models && !symbolic && !closed_store && !record_paths && !structural_wf && !fold_step && !map_cancel && !map_updates && !record_concat && !joined_reads && !branch_reads && !vector_slice && !field_slice && !frame_reads && !signed_ranges && !offset_frames && !big_integers && cert.profile != version.profile())
        || cert.base != base
        || cert.id != obligation.id
        || cert.goal != g.bundle.goal_names[i].digest
    {
        return Err(
            "native evidence does not match the regenerated profile, base or obligation".into(),
        );
    }
    if cert.encode()? != bytes {
        return Err("noncanonical native evidence".into());
    }
    if cert.prepared && version != Version::V4 {
        return Err("native goal preparation outside makoto-linear/4".into());
    }
    let lifted = |t: &Translation| matches!(t, Translation::LiftedProducts);
    if !big_integers
        && (lifted(&cert.translation)
            || cert.components.iter().any(lifted)
            || cert.steps.iter().any(|s| matches!(s, derivation::Step::By(t) if lifted(t))))
    {
        return Err("lifted products outside the big integer interpretation".into());
    }
    let selected = obligation.for_model_proof(symbolic);
    let obligation = selected.as_ref();
    single_scope(&obligation.goal)?;
    let prepared_goal;
    let goal = if contracts {
        prepared_goal = linear4::prepare_contract_cases(&obligation.goal, definitions)?;
        &prepared_goal
    } else if models {
        prepared_goal = linear4::prepare_contract_models(&obligation.goal, definitions)?;
        &prepared_goal
    } else if symbolic {
        prepared_goal = linear4::prepare_symbolic_models(obligation, definitions)?;
        &prepared_goal
    } else if joined_reads {
        prepared_goal = linear4::prepare_joined_reads(&obligation.goal, definitions)?;
        &prepared_goal
    } else if branch_reads {
        prepared_goal = linear4::prepare_branch_reads(&obligation.goal, definitions)?;
        &prepared_goal
    } else if frame_reads {
        prepared_goal = linear4::prepare_frame_reads(&obligation.goal, definitions)?;
        &prepared_goal
    } else if signed_ranges {
        prepared_goal = linear4::prepare_signed_ranges(&obligation.goal, definitions)?;
        &prepared_goal
    } else if offset_frames {
        prepared_goal = linear4::prepare_offset_frames(&obligation.goal, definitions)?;
        &prepared_goal
    } else if halves {
        prepared_goal = linear4::prepare_contiguous(&obligation.goal, definitions)?;
        &prepared_goal
    } else if push {
        prepared_goal = linear4::prepare_push(&obligation.goal, definitions)?;
        &prepared_goal
    } else if host {
        prepared_goal = linear4::prepare_host(&obligation.goal, definitions)?;
        &prepared_goal
    } else if crypto {
        prepared_goal = linear4::prepare_crypto(&obligation.goal, definitions)?;
        &prepared_goal
    } else if constructor {
        prepared_goal = linear4::prepare_constructor(&obligation.goal, definitions)?;
        &prepared_goal
    } else if data {
        prepared_goal = linear4::prepare_guarded_data(&obligation.goal, definitions)?;
        &prepared_goal
    } else if records {
        prepared_goal = linear4::prepare_records(&obligation.goal, definitions)?;
        &prepared_goal
    } else if finite {
        prepared_goal = linear4::prepare_collections(&obligation.goal, definitions)?;
        &prepared_goal
    } else if equality {
        prepared_goal = linear4::prepare_equality(&obligation.goal, definitions)?;
        &prepared_goal
    } else if sequences {
        prepared_goal = linear4::prepare_sequences(&obligation.goal, definitions)?;
        &prepared_goal
    } else if closed_store {
        prepared_goal = linear4::prepare_closed_store(&obligation.goal, definitions)?;
        &prepared_goal
    } else if record_paths {
        prepared_goal = linear4::prepare_record_paths(&obligation.goal, definitions)?;
        &prepared_goal
    } else if structural_wf {
        prepared_goal = linear4::prepare_structural_wf(&obligation.goal, definitions)?;
        &prepared_goal
    } else if fold_step {
        prepared_goal = linear4::prepare_fold_step(&obligation.goal, definitions)?;
        &prepared_goal
    } else if map_cancel {
        prepared_goal = linear4::prepare_map_cancel(&obligation.goal, definitions)?;
        &prepared_goal
    } else if map_updates {
        prepared_goal = linear4::prepare_map_updates(&obligation.goal, definitions)?;
        &prepared_goal
    } else if record_concat {
        prepared_goal = linear4::prepare_record_concat(&obligation.goal, definitions)?;
        &prepared_goal
    } else if vector_slice {
        prepared_goal = linear4::prepare_vector_slice(&obligation.goal)?;
        &prepared_goal
    } else if field_slice {
        prepared_goal = linear4::prepare_field_slice(&obligation.goal, definitions)?;
        &prepared_goal
    } else if big_integers {
        prepared_goal = linear4::prepare_big_integers(&obligation.goal, definitions)?;
        &prepared_goal
    } else if cert.prepared {
        prepared_goal = linear4::prepare(&obligation.goal, definitions)?;
        &prepared_goal
    } else {
        &obligation.goal
    };
    // A preparation can copy a quantifier into another scope.
    single_scope(goal)?;
    if !matches!(cert.translation, Translation::Pruned) && !cert.cuts.is_empty() {
        return Err("unexpected native prefix selections".into());
    }
    if !matches!(cert.translation, Translation::Tree) && !cert.steps.is_empty() {
        return Err("unexpected native proof tree".into());
    }
    let branches = if matches!(cert.translation, Translation::Tree) {
        if !cert.components.is_empty() {
            return Err("unexpected tree component selections".into());
        }
        derivation::replay(goal, definitions, &cert.steps, cert.weights.len())?
    } else if matches!(cert.translation, Translation::Pruned) {
        if !cert.components.is_empty() || cert.cuts.is_empty() {
            return Err("invalid native prefix derivation".into());
        }
        lower::replay_cuts(&abstraction::prepare(goal, definitions)?, &cert.cuts)?
    } else if matches!(
        cert.translation,
        Translation::Components
            | Translation::Cases
            | Translation::Induction
            | Translation::CaseComponents
            | Translation::DiscreteRanges
            | Translation::DiscreteCases
            | Translation::ContractCases
            | Translation::InvertedCases
            | Translation::FiniteRange
            | Translation::Control
            | Translation::WordCases
    ) {
        let goals = component_goals(cert.translation, goal, definitions)?;
        if goals.len() != cert.components.len() {
            return Err("native component count does not match the regenerated goal".into());
        }
        let mut branches = Vec::new();
        for (goal, &translation) in goals.iter().zip(&cert.components) {
            let (part, _) = matrices(translation, definitions, goal)?;
            branches.extend(part);
            if branches.len() > cert.weights.len() {
                return Err("native component is missing its witnesses".into());
            }
        }
        branches
    } else {
        if !cert.components.is_empty() {
            return Err("unexpected native component selections".into());
        }
        matrices(cert.translation, definitions, goal)?.0
    };
    if branches.is_empty() || branches.len() != cert.weights.len() {
        return Err("native evidence has the wrong number of branches".into());
    }
    #[cfg(test)]
    audit::matrices(&branches);
    for (branch, weights) in branches.iter().zip(&cert.weights) {
        if !kernel::check(branch, weights).map_err(ReplayError::Inconclusive)? {
            return Err("Makoto rejected the arithmetic witness".into());
        }
    }
    Ok(())
}

pub(crate) fn replay(
    definitions: &ukehi::DefinitionBodies,
    g: &Generated,
    base: Digest,
    i: usize,
    bytes: &[u8],
) -> Outcome {
    match check(definitions, g, base, i, bytes) {
        Ok(()) => Outcome::Accepted {
            evidence: bytes.to_vec(),
            digest: digest(DigestKind::Evidence, bytes),
            axioms: Default::default(),
            cached: false,
        },
        Err(ReplayError::Rejected(msg)) => open(OpenReason::Rejected, msg),
        Err(ReplayError::Inconclusive(msg)) => open(OpenReason::Inconclusive, msg),
    }
}

/// Dispatch the extra wire type only for an independently regenerated
/// closed-test goal. Ordinary arithmetic certificates always use replay().
pub(crate) fn replay_evidence(
    definitions: &ukehi::DefinitionBodies,
    g: &Generated,
    base: Digest,
    i: usize,
    bytes: &[u8],
) -> Outcome {
    if let Some(result) = closed_test::check(g, base, i, bytes) {
        return match result {
            Ok(()) => Outcome::Accepted {
                evidence: bytes.to_vec(),
                digest: digest(DigestKind::Evidence, bytes),
                axioms: Default::default(),
                cached: false,
            },
            Err(msg) => open(OpenReason::Rejected, msg),
        };
    }
    replay(definitions, g, base, i, bytes)
}

/// Producer only. The witness store may hold evidence for the same statement in
/// another package or under another obligation ID. Preserve the original proof
/// interpretation (including the contiguous variant) and every witness field.
/// Only the three package-specific bindings change. Never apply this to evidence
/// from a release: the verifier must require the original bytes and bindings.
pub(crate) fn replay_cached(
    definitions: &ukehi::DefinitionBodies,
    g: &Generated,
    base: Digest,
    i: usize,
    bytes: &[u8],
) -> Outcome {
    let current = &g.bundle.goal_names[i];
    let rebound = (|| {
        let mut cert: Certificate = serde_json::from_slice(bytes).ok()?;
        if cert.base == base && cert.id == current.id && cert.goal == current.digest {
            return None;
        }
        // Do not repair malformed or noncanonical candidates by reserializing them.
        if cert.encode().ok()? != bytes {
            return None;
        }
        cert.base = base;
        cert.id.clone_from(&current.id);
        cert.goal = current.digest;
        cert.encode().ok()
    })();
    replay_evidence(definitions, g, base, i, rebound.as_deref().unwrap_or(bytes))
}

pub(crate) fn produce(
    definitions: &ukehi::DefinitionBodies,
    g: &Generated,
    base: Digest,
    i: usize,
) -> Outcome {
    search(definitions, g, base, i, &mut 0)
}

/// Count each invocation of the same serialized-evidence checker used by independent verify.
///
/// Under `makoto-linear/4` the version 3 translations are tried first on the goal as
/// generated, so a goal that uses no version 4 shape gets the version 3 evidence (A3 §5).
/// Only then is the goal prepared by the version 4 rules and searched again.
pub(crate) fn search(
    definitions: &ukehi::DefinitionBodies,
    g: &Generated,
    base: Digest,
    i: usize,
    replays: &mut usize,
) -> Outcome {
    let obligation = &g.obligations.list[i];
    let ordinary = obligation.for_model_proof(false);
    let goal = &ordinary.goal;
    if Version::of(g) == Version::V4 {
        if let Ok(prepared) = linear4::prepare_contract_models(goal, definitions) {
            return search_goal(definitions, g, base, i, &prepared, Some(CONTRACT_MODELS), replays);
        }
        if let Ok(prepared) = linear4::prepare_contract_cases(goal, definitions) {
            return search_goal(definitions, g, base, i, &prepared, Some(FINITE_CONTRACTS), replays);
        }
    }
    let first = search_goal(definitions, g, base, i, goal, None, replays);
    if Version::of(g) != Version::V4 || matches!(first, Outcome::Accepted { .. }) {
        return first;
    }
    let standard = match linear4::prepare(goal, definitions) {
        Ok(prepared) if prepared != *goal => {
            search_goal(definitions, g, base, i, &prepared, Some(PROFILE_4), replays)
        }
        _ => first,
    };
    if matches!(standard, Outcome::Accepted { .. }) {
        return standard;
    }
    let halves = match linear4::prepare_contiguous(goal, definitions) {
        Ok(prepared) => search_goal(definitions, g, base, i, &prepared, Some(CONTIGUOUS), replays),
        Err(_) => standard,
    };
    if matches!(halves, Outcome::Accepted { .. }) {
        return halves;
    }
    let push = match linear4::prepare_push(goal, definitions) {
        Ok(prepared) => search_goal(definitions, g, base, i, &prepared, Some(GUARDED_PUSH), replays),
        Err(_) => halves,
    };
    if matches!(push, Outcome::Accepted { .. }) {
        return push;
    }
    let host = match linear4::prepare_host(goal, definitions) {
        Ok(prepared) => search_goal(definitions, g, base, i, &prepared, Some(HOST_EQUALITY), replays),
        Err(_) => push,
    };
    if matches!(host, Outcome::Accepted { .. }) {
        return host;
    }
    let crypto = match linear4::prepare_crypto(goal, definitions) {
        Ok(prepared) => search_goal(definitions, g, base, i, &prepared, Some(CRYPTO_EQUALITY), replays),
        Err(_) => host,
    };
    if matches!(crypto, Outcome::Accepted { .. }) {
        return crypto;
    }
    let constructor = match linear4::prepare_constructor(goal, definitions) {
        Ok(prepared) => search_goal(definitions, g, base, i, &prepared, Some(CLOSED_CONSTRUCTOR), replays),
        Err(_) => crypto,
    };
    if matches!(constructor, Outcome::Accepted { .. }) {
        return constructor;
    }
    let data = match linear4::prepare_guarded_data(goal, definitions) {
        Ok(prepared) => search_goal(definitions, g, base, i, &prepared, Some(GUARDED_DATA), replays),
        Err(_) => constructor,
    };
    if matches!(data, Outcome::Accepted { .. }) {
        return data;
    }
    let collections = match linear4::prepare_collections(goal, definitions) {
        Ok(prepared) => search_goal(definitions, g, base, i, &prepared, Some(FINITE_COLLECTIONS), replays),
        Err(_) => data,
    };
    if matches!(collections, Outcome::Accepted { .. }) {
        return collections;
    }
    let records = match linear4::prepare_records(goal, definitions) {
        Ok(prepared) => search_goal(definitions, g, base, i, &prepared, Some(RECORD_CASES), replays),
        Err(_) => collections,
    };
    if matches!(records, Outcome::Accepted { .. }) {
        return records;
    }
    let equality = match linear4::prepare_equality(goal, definitions) {
        Ok(prepared) => search_goal(definitions, g, base, i, &prepared, Some(CONSTRUCTOR_EQUALITY), replays),
        Err(_) => records,
    };
    if matches!(equality, Outcome::Accepted { .. }) {
        return equality;
    }
    // A missing interpretation leaves the previous refusal intact. Each
    // candidate goes through the same original-goal replay as verify.
    let mut outcome = equality;
    type Prepare = fn(&ukehi::Goal, &ukehi::DefinitionBodies) -> linear4::R<ukehi::Goal>;
    let candidates: [(&str, Prepare); 13] = [
        (RECORD_SEQUENCES, linear4::prepare_sequences),
        (CLOSED_STORE, linear4::prepare_closed_store),
        (RECORD_PATHS, linear4::prepare_record_paths),
        (STRUCTURAL_WF, linear4::prepare_structural_wf),
        (FOLD_STEP, linear4::prepare_fold_step),
        (MAP_CANCEL, linear4::prepare_map_cancel),
        (MAP_UPDATES, linear4::prepare_map_updates),
        (RECORD_CONCAT, linear4::prepare_record_concat),
        (JOINED_READS, linear4::prepare_joined_reads),
        (BRANCH_READS, linear4::prepare_branch_reads),
        (FRAME_READS, linear4::prepare_frame_reads),
        (SIGNED_RANGES, linear4::prepare_signed_ranges),
        (OFFSET_FRAMES, linear4::prepare_offset_frames),
    ];
    for (profile, prepare) in candidates {
        if let Ok(prepared) = prepare(goal, definitions) {
            outcome = search_goal(definitions, g, base, i, &prepared, Some(profile), replays);
            if matches!(outcome, Outcome::Accepted { .. }) {
                break;
            }
        }
    }
    if !matches!(outcome, Outcome::Accepted { .. }) {
        if let Ok(prepared) = linear4::prepare_symbolic_models(obligation, definitions) {
            outcome = search_goal(definitions, g, base, i, &prepared, Some(SYMBOLIC_MODELS), replays);
        }
    }
    if !matches!(outcome, Outcome::Accepted { .. }) {
        if let Some(bytes) = closed_test::candidate(g, base, i) {
            *replays += 1;
            outcome = replay_evidence(definitions, g, base, i, &bytes);
        }
    }
    if !matches!(outcome, Outcome::Accepted { .. }) {
        if let Ok(prepared) = linear4::prepare_vector_slice(goal) {
            outcome = search_goal(definitions, g, base, i, &prepared, Some(VECTOR_SLICE), replays);
        }
    }
    if !matches!(outcome, Outcome::Accepted { .. }) {
        if let Ok(prepared) = linear4::prepare_field_slice(goal, definitions) {
            outcome = search_goal(definitions, g, base, i, &prepared, Some(FIELD_SLICE), replays);
        }
    }
    if !matches!(outcome, Outcome::Accepted { .. }) {
        if let Ok(prepared) = linear4::prepare_big_integers(goal, definitions) {
            outcome = search_goal(definitions, g, base, i, &prepared, Some(BIG_INTEGERS), replays);
        }
    }
    outcome
}

fn search_goal(
    definitions: &ukehi::DefinitionBodies,
    g: &Generated,
    base: Digest,
    i: usize,
    goal: &ukehi::Goal,
    preparation: Option<&str>,
    replays: &mut usize,
) -> Outcome {
    let mut replay_candidate = |bytes: &[u8]| {
        *replays += 1;
        replay(definitions, g, base, i, bytes)
    };
    let profile = preparation.unwrap_or(Version::of(g).profile());
    let prepared = preparation.is_some();
    let big = preparation == Some(BIG_INTEGERS);
    let mut failure = None;
    let general = [
        Translation::Direct,
        Translation::Bounds,
        Translation::Congruence,
        Translation::PointwiseStore,
        Translation::Expanded,
        Translation::Contextual,
        Translation::Focused,
        Translation::Computed,
        Translation::Grounded,
        Translation::ConcreteEncodings,
        Translation::Sliced,
        Translation::Polynomial,
        Translation::IntegerRelations,
        Translation::Affine,
        Translation::ArithmeticClasses,
        Translation::AffineClasses,
        Translation::PredicateFacts,
        Translation::FunctionBounds,
        Translation::BoundedWords,
        Translation::IntegerCuts,
        Translation::FocusedCuts,
        Translation::Abstract,
        Translation::Frames,
        Translation::ReadChain,
        Translation::PackedWord,
        Translation::FrameObservations,
        Translation::GuardedCalculation,
        Translation::RejectedCell,
        Translation::CallFootprint,
        Translation::CheckedCallValue,
        Translation::FrameReturn,
        Translation::CopyStep,
        Translation::Sparse,
        Translation::Thin,
        Translation::Relational,
        Translation::Recursive,
        Translation::RecursiveCore,
    ];
    let translations: &[Translation] = if big { &BIG_INTEGER_SEARCH } else { &general };
    for &translation in translations {
        match witness_with(translation, definitions, goal, prepared) {
            Ok(weights) => {
                let cert = Certificate {
                    profile: profile.into(),
                    base,
                    id: g.obligations.list[i].id.clone(),
                    goal: g.bundle.goal_names[i].digest,
                    translation,
                    components: Vec::new(),
                    steps: Vec::new(),
                    cuts: Vec::new(),
                    prepared,
                    weights,
                };
                return match cert.encode() {
                    Ok(bytes) => replay_candidate(&bytes),
                    Err(msg) => open(OpenReason::NoEvidence, msg),
                };
            }
            Err(reason) if reason.contains("no observed recursive application") => {}
            Err(reason) => failure = Some(reason),
        }
    }
    if let Ok((cuts, branches)) =
        abstraction::prepare(goal, definitions).and_then(|p| lower::find_cuts(&p))
    {
        if !cuts.is_empty() {
            if let Some(weights) = branches
                .iter()
                .map(|r| if prepared { search::refute_wide(r) } else { search::refute(r) })
                .collect::<Option<Vec<_>>>()
            {
                let cert = Certificate {
                    profile: profile.into(),
                    base,
                    id: g.obligations.list[i].id.clone(),
                    goal: g.bundle.goal_names[i].digest,
                    translation: Translation::Pruned,
                    components: vec![],
                    steps: Vec::new(),
                    cuts,
                    prepared,
                    weights,
                };
                return match cert.encode() {
                    Ok(bytes) => replay_candidate(&bytes),
                    Err(e) => open(OpenReason::NoEvidence, e),
                };
            }
        }
    }
    let general = [
        Translation::Components,
        Translation::Cases,
        Translation::WordCases,
        Translation::CaseComponents,
        Translation::Control,
        Translation::FiniteRange,
        Translation::InvertedCases,
        Translation::ContractCases,
        Translation::DiscreteCases,
        Translation::DiscreteRanges,
        Translation::Induction,
    ];
    let rules: &[Translation] = if big { &[Translation::Components, Translation::Control] } else { &general };
    for &rule in rules {
        let Ok(goals) = component_goals(rule, goal, definitions) else {
            continue;
        };
        let mut components = Vec::new();
        let mut weights = Vec::new();
        for part in &goals {
            let choices = [
                Translation::Bounds,
                Translation::Congruence,
                Translation::PointwiseStore,
                Translation::Direct,
                Translation::Sparse,
                Translation::Thin,
                Translation::Polynomial,
                Translation::IntegerRelations,
                Translation::Affine,
                Translation::ArithmeticClasses,
                Translation::AffineClasses,
                Translation::FunctionBounds,
                Translation::BoundedWords,
                Translation::Abstract,
                Translation::Frames,
                Translation::ReadChain,
                Translation::PackedWord,
                Translation::FrameObservations,
                Translation::GuardedCalculation,
                Translation::RejectedCell,
                Translation::CallFootprint,
                Translation::CheckedCallValue,
                Translation::FrameReturn,
                Translation::CopyStep,
                Translation::Grounded,
                Translation::ConcreteEncodings,
                Translation::PredicateFacts,
                Translation::Focused,
                Translation::Relational,
                Translation::Recursive,
                Translation::RecursiveCore,
            ];
            let choices: &[Translation] = if big { &BIG_INTEGER_SEARCH } else { &choices };
            let Some((choice, found)) = choices
                .iter()
                .copied()
                .find_map(|choice| witness_with(choice, definitions, part, prepared).ok().map(|w| (choice, w)))
            else {
                break;
            };
            components.push(choice);
            weights.extend(found);
        }
        if components.len() == goals.len() {
            let cert = Certificate {
                profile: profile.into(),
                base,
                id: g.obligations.list[i].id.clone(),
                goal: g.bundle.goal_names[i].digest,
                translation: rule,
                components,
                steps: Vec::new(),
                cuts: Vec::new(),
                prepared,
                weights,
            };
            return match cert.encode() {
                Ok(bytes) => replay_candidate(&bytes),
                Err(msg) => open(OpenReason::NoEvidence, msg),
            };
        }
    }
    if big {
        return open(OpenReason::NoEvidence, failure.unwrap_or_default());
    }
    if let Some((steps, weights)) = derivation::produce(goal, definitions) {
        let cert = Certificate {
            profile: profile.into(),
            base,
            id: g.obligations.list[i].id.clone(),
            goal: g.bundle.goal_names[i].digest,
            translation: Translation::Tree,
            steps,
            components: Vec::new(),
            cuts: Vec::new(),
            prepared,
            weights,
        };
        return match cert.encode() {
            Ok(bytes) => replay_candidate(&bytes),
            Err(msg) => open(OpenReason::NoEvidence, msg),
        };
    }
    open(OpenReason::NoEvidence, failure.unwrap_or_default())
}

fn component_goals(
    rule: Translation,
    goal: &ukehi::Goal,
    definitions: &ukehi::DefinitionBodies,
) -> Result<Vec<ukehi::Goal>, String> {
    single_scope(goal)?;
    let goals = match rule {
        Translation::DiscreteCases => discrete::goals(goal, definitions)?,
        Translation::DiscreteRanges => discrete_ranges::goals(goal, definitions)?,
        Translation::ContractCases => derivation::contract_goals(goal, definitions)?,
        Translation::InvertedCases => derivation::inverted_goals(goal, definitions)?,
        Translation::FiniteRange => finite::goals(goal, definitions)?,
        Translation::Control => cases::control(goal, definitions)?,
        Translation::Cases => cases::goals(goal, definitions)?,
        Translation::CaseComponents => cases::components(goal, definitions)?,
        Translation::WordCases => masks::goals(goal, definitions)?,
        Translation::Induction => {
            let obligations = definitions.recursive_induction_goals(goal)?;
            if obligations.len() < 2 || obligations.len() > 64 {
                return Err("invalid number of induction steps".into());
            }
            let mut results = Vec::new();
            for obligation in obligations {
                results.extend(sequent::components(&obligation, definitions)?);
                if results.len() > 128 {
                    return Err("native proof limit: induction subgoals".into());
                }
            }
            results
        }
        Translation::Components => sequent::components(goal, definitions)?,
        _ => return Err("not a composite native translation".into()),
    };
    if goals.is_empty() {
        return Err("native composite derivation has no subgoals".into());
    }
    Ok(goals)
}

fn witness(
    translation: Translation,
    definitions: &ukehi::DefinitionBodies,
    goal: &ukehi::Goal,
) -> Result<Vec<Vec<u64>>, String> {
    witness_with(translation, definitions, goal, false)
}

/// [0.2] A prepared `makoto-linear/4` goal is searched with exact combined constants.
fn witness_with(
    translation: Translation,
    definitions: &ukehi::DefinitionBodies,
    goal: &ukehi::Goal,
    prepared: bool,
) -> Result<Vec<Vec<u64>>, String> {
    let (branches, omitted) = matrices(translation, definitions, goal)?;
    branches
        .iter()
        .map(|rows| match translation {
            Translation::LiftedProducts => simplex::refute(rows),
            _ if prepared => search::refute_wide(rows),
            _ => search::refute(rows),
        })
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| {
            omitted.map_or_else(
                || "no bounded linear refutation".into(),
                |why| format!("no bounded linear refutation; omitted premise: {why}"),
            )
        })
}

/// Exercise the production and replay paths without modifying a package or its lock.
pub fn coverage(ctx: &Ctx, report: Option<&Path>) -> i32 {
    let Some(pkg) = ctx.load() else {
        return FAILURE;
    };
    let g = match prove::generate_goals(&pkg) {
        Ok(g) => g,
        Err(ds) => {
            ctx.diags(&ds, &pkg.map);
            return FAILURE;
        }
    };
    let definitions = match ukehi::DefinitionBodies::from_program(pkg.program()) {
        Ok(definitions) => definitions,
        Err(d) => {
            ctx.reporter.diagnostic(&d, &pkg.map);
            return FAILURE;
        }
    };
    let base = base(&g, &identity().kernel.build);
    #[derive(Deserialize)]
    struct ReplayedRule {
        test_reduction: Option<closed_test::Reduction>,
        profile: String,
        translation: String,
    }
    let results = prove::parallel(
        g.obligations.len(),
        prove::default_jobs(),
        &|_| true,
        &|i| {
            let mut replays = 0;
            let start = std::time::Instant::now();
            let outcome = search(&definitions, &g, base, i, &mut replays);
            let elapsed = start.elapsed();
            let result = match outcome {
                Outcome::Accepted { evidence, .. } => serde_json::from_slice::<ReplayedRule>(&evidence)
                    .map_err(|e| format!("invalid replayed certificate in coverage report: {e}")),
                Outcome::Open { diagnostic, .. } => Err(diagnostic.message),
            };
            (result, replays, elapsed)
        },
    );
    let mut accepted = 0;
    let mut reasons = BTreeMap::<String, usize>::new();
    let mut details = Vec::with_capacity(g.obligations.len());
    let mut translations = BTreeMap::<String, usize>::new();
    let mut instances = instance_report::InstanceReport::new(&pkg);
    for (i, (o, result)) in g.obligations.list.iter().zip(results).enumerate() {
        let result = result.map(|(result, replays, elapsed)| {
            instances.record(&o.item, result.is_ok(), replays, elapsed);
            result
        });
        let (translation, evidence_profile, reduction, reason) = match result.unwrap_or_else(|| Err("no result".into())) {
            Ok(rule) => {
                accepted += 1;
                (Some(rule.translation), Some(rule.profile), rule.test_reduction, None)
            }
            Err(message) => {
                *reasons.entry(message.clone()).or_default() += 1;
                (None, None, None, Some(message))
            }
        };
        let translation = json!(translation);
        if let Some(name) = translation.as_str() {
            *translations.entry(name.to_string()).or_default() += 1;
        }
        let mut detail = json!({
            "id": o.id, "class": o.class.as_str(), "goal_digest": g.bundle.goal_names[i].digest,
            "evidence_profile": evidence_profile,
            "replayed": translation.is_string(), "translation": translation, "open_reason": reason,
        });
        if let Some(original) = g.closed_tests.as_ref().and_then(|ctx| ctx.modular_digest(i)) {
            detail["modular_goal_digest"] = json!(original);
        }
        if let Some(reduction) = reduction {
            detail["test_reduction"] = json!(reduction);
        }
        details.push(detail);
    }
    let total = g.obligations.len();
    let admission = check_definitions(&g, &definitions)
        .err()
        .and_then(|ds| ds.into_vec().into_iter().next())
        .map(|d| d.message);
    let unadmitted: Vec<_> = unadmitted(&g, &definitions)
        .map(|(name, reason)| json!({"definition": name, "reason": reason}))
        .collect();
    let profile = PackageVersion::of(&g).profile();
    let generic_items = instances.emit(ctx, &pkg);
    let data = json!({"profile":profile,"package":pkg.name(),"source_tree":pkg.inventory.tree,"base":base,
        "generic_items":generic_items,
        "replayed":accepted,"total":total,"open":total-accepted,"open_reasons":reasons,"translation_counts":translations,
        "definition_admission_error":admission,"unadmitted_definitions":unadmitted,"obligations":details});
    if let Some(path) = report {
        let mut bytes = serde_json::to_vec_pretty(&data).expect("JSON report");
        bytes.push(b'\n');
        if let Err(e) = write_atomic(path, &bytes) {
            ctx.reporter.diagnostic(
                &Diagnostic::error(
                    crate::codes::IO,
                    Span::DUMMY,
                    format!("could not write {}: {e}", path.display()),
                ),
                &pkg.map,
            );
            return FAILURE;
        }
    }
    ctx.reporter.status(
        "Saniwa",
        format!(
            "{profile} replayed {accepted}/{total} goals; {} open (coverage only)",
            total - accepted
        ),
    );
    ctx.reporter.record("proof-coverage", data);
    SUCCESS
}

#[cfg(test)]
mod replay_tests;
