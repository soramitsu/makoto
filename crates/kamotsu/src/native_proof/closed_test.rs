//! The second disjunct of Ukehi's closed-test goal. The proof object selects
//! neither a program nor a path. Regenerate both from validated source, with
//! fresh reduction state for replay and no reliance on search or test reports.
use super::{Generated, MAX_EVIDENCE_BYTES, PROFILE_5};
use crate::{codes, prove};
use makoto_base::{Diagnostics, Digest};
use makoto_core::{FnId, Program};
use makoto_interp::TestReduction;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

#[derive(Debug, Default)]
struct Reductions {
    producer: OnceLock<Option<TestReduction>>,
    checker: OnceLock<Option<TestReduction>>,
}

#[derive(Debug)]
struct Site {
    test: FnId,
    statement: u32,
    original: Digest,
}

/// Scoped to one regenerated package. A complete evaluation establishes the
/// visit counts of *all* direct assertions in a test. Share that work between
/// sites, never between the producer and verifier or across different programs.
#[derive(Debug)]
pub(crate) struct ClosedTests {
    program: Program,
    sites: BTreeMap<usize, Site>,
    tests: BTreeMap<FnId, Reductions>,
}

impl ClosedTests {
    pub(crate) fn bind(g: &mut Generated, p: &Program) -> Result<(), Diagnostics> {
        if g.obligations.rules != ukehi::Rules::V2 || g.closed_tests.is_some() {
            return Err(prove::one(
                codes::INTERNAL_MISMATCH,
                "expected fresh rules-2 modular goals",
            ));
        }
        let core = p
            .digest()
            .map_err(|e| prove::one(codes::INTERNAL_MISMATCH, format!("invalid Core: {e}")))?;
        let candidates = ukehi::closed_test_sites(p);
        let mut tests = BTreeMap::new();
        let mut sites = BTreeMap::new();
        for (i, goal) in g.bundle.goal_names.iter_mut().enumerate() {
            let Some(&(test, statement)) = candidates.get(&goal.id) else {
                continue;
            };
            let o = &g.obligations.list[i];
            if o.id != goal.id
                || o.class != ukehi::Class::Assert
                || o.site != Some(makoto_core::Site(statement))
                || o.item != p.fns[test.index()].name.to_string()
            {
                return Err(prove::one(
                    codes::INTERNAL_MISMATCH,
                    "inconsistent closed-test site",
                ));
            }
            sites.insert(
                i,
                Site {
                    test,
                    statement,
                    original: goal.digest,
                },
            );
            tests.entry(test).or_default();
            goal.statement =
                ukehi::closed_test_statement(&core.to_string(), &goal.id, &goal.statement);
            goal.digest = ukehi::closed_test_digest(
                &g.bundle.prelude_digest,
                &g.bundle.definitions_digest,
                &goal.statement,
            );
        }
        if sites.len() != candidates.len() {
            return Err(prove::one(
                codes::INTERNAL_MISMATCH,
                "missing closed-test obligation",
            ));
        }
        g.bundle.closed_test_rules = true;
        g.closed_tests = Some(Arc::new(Self {
            program: p.clone(),
            sites,
            tests,
        }));
        Ok(())
    }

    pub(super) fn modular_digest(&self, i: usize) -> Option<Digest> {
        Some(self.sites.get(&i)?.original)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Reduction {
    steps: u64,
    visits: u64,
}

impl Reduction {
    fn at(run: &TestReduction, site: &Site) -> Self {
        Self {
            steps: run.steps,
            visits: run.visits.get(&site.statement).copied().unwrap_or(0),
        }
    }
}

// A separate top-level receipt. It cannot occur as a component or a step of
// the arithmetic proof language. That wire format is unchanged.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    profile: String,
    base: Digest,
    id: String,
    goal: Digest,
    translation: String,
    test_reduction: Reduction,
}

impl Receipt {
    fn encode(&self) -> Option<Vec<u8>> {
        let value = serde_json::to_value(self).ok()?;
        let bytes = makoto_base::to_canonical(&value).ok()?.into_bytes();
        (bytes.len() <= MAX_EVIDENCE_BYTES).then_some(bytes)
    }
}

pub(super) fn candidate(g: &Generated, base: Digest, i: usize) -> Option<Vec<u8>> {
    let ctx = g.closed_tests.as_ref()?;
    let site = ctx.sites.get(&i)?;
    let run = ctx.tests[&site.test]
        .producer
        .get_or_init(|| makoto_interp::normalize_test(&ctx.program, site.test))
        .as_ref()?;
    let goal = &g.bundle.goal_names[i];
    Receipt {
        profile: PROFILE_5.into(),
        base,
        id: goal.id.clone(),
        goal: goal.digest,
        translation: "closed_test".into(),
        test_reduction: Reduction::at(run, site),
    }
    .encode()
}

/// None delegates to the independent modular checker. Only an exact, canonical
/// receipt for this specific closed assertion may use the reduction rule.
pub(super) fn check(
    g: &Generated,
    base: Digest,
    i: usize,
    bytes: &[u8],
) -> Option<Result<(), &'static str>> {
    let ctx = g.closed_tests.as_ref()?;
    let site = ctx.sites.get(&i)?;
    if bytes.len() > MAX_EVIDENCE_BYTES {
        return Some(Err("native proof exceeds the evidence byte limit"));
    }
    let receipt: Receipt = serde_json::from_slice(bytes).ok()?;
    let goal = &g.bundle.goal_names[i];
    if receipt.profile != PROFILE_5
        || receipt.translation != "closed_test"
        || receipt.base != base
        || receipt.goal != goal.digest
        || receipt.id != goal.id
    {
        return Some(Err(
            "closed-test evidence does not match the regenerated profile, base or obligation",
        ));
    }
    if receipt.encode().as_deref() != Some(bytes) {
        return Some(Err("noncanonical closed-test evidence"));
    }
    let Some(run) = ctx.tests[&site.test]
        .checker
        .get_or_init(|| makoto_interp::normalize_test(&ctx.program, site.test))
    else {
        return Some(Err("test did not reduce completely with true assertions"));
    };
    if receipt.test_reduction != Reduction::at(run, site) {
        return Some(Err(
            "closed-test reduction differs from the checked execution",
        ));
    }
    Some(Ok(()))
}
